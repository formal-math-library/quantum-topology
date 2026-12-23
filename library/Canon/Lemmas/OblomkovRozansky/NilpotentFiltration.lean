import Canon.Lemmas.OblomkovRozansky.TensorContraction
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Algebra.Basic

/-!
# The filtration for the contraction of a twisted factorisation

Finitely many locally nilpotent operators whose brackets are combinations of operators of larger
height, as for the Lie algebra of a unipotent group, have an exhaustive filtration by the vectors
annihilated by all words of a given length (`exists_mem_annihilatedFiltration`).  So a map
`T : W → R ⊗ W` that is such an action up to terms raising a finite filtration lowers an
exhaustive filtration (`exists_loweredFiltration`): this is the hypothesis on the twist in
`IsSliceComplex.exists_twist_contraction`.
-/

open TensorProduct

namespace OblomkovRozansky

variable {K : Type*} [CommRing K] {W : Type*} [AddCommGroup W] [Module K W] {κ : Type*}

/-- The vectors killed by all words of the given length in some of the operators. -/
def annihilatedFiltration (N : κ → Module.End K W) (s : Set κ) : ℕ → Submodule K W
  | 0 => ⊥
  | j + 1 => ⨅ c ∈ s, (annihilatedFiltration N s j).comap (N c)

/-- Membership in a step of the filtration. -/
theorem mem_annihilatedFiltration_succ {N : κ → Module.End K W} {s : Set κ} {j : ℕ} {v : W} :
    v ∈ annihilatedFiltration N s (j + 1) ↔ ∀ c ∈ s, N c v ∈ annihilatedFiltration N s j := by
  simp [annihilatedFiltration]

/-- The filtration increases. -/
theorem monotone_annihilatedFiltration (N : κ → Module.End K W) (s : Set κ) :
    Monotone (annihilatedFiltration N s) := by
  refine monotone_nat_of_le_succ fun j => ?_
  induction j with
  | zero => exact bot_le
  | succ j ih =>
    exact fun v hv => mem_annihilatedFiltration_succ.2 fun c hc =>
      ih (mem_annihilatedFiltration_succ.1 hv c hc)

/-- An operator whose brackets with the given ones are combinations of them preserves the
filtration. -/
theorem apply_mem_annihilatedFiltration {N : κ → Module.End K W} {s : Set κ} {a : Module.End K W}
    (ha : ∀ c ∈ s, N c * a - a * N c ∈ Submodule.span K (N '' s)) {j : ℕ} {v : W}
    (hv : v ∈ annihilatedFiltration N s j) : a v ∈ annihilatedFiltration N s j := by
  induction j generalizing v with
  | zero =>
    obtain rfl := (Submodule.mem_bot K).1 hv
    rw [map_zero]
    exact zero_mem _
  | succ j ih =>
    rw [mem_annihilatedFiltration_succ] at hv ⊢
    intro c hc
    have hspan : ∀ f ∈ Submodule.span K (N '' s), f v ∈ annihilatedFiltration N s j := fun f hf => by
      induction hf using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨b, hb, rfl⟩ := hg
        exact hv b hb
      | zero => exact zero_mem _
      | add f g _ _ hf hg => exact add_mem hf hg
      | smul r f _ hf => exact Submodule.smul_mem _ r hf
    have h1 := hspan _ (ha c hc)
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at h1
    simpa using add_mem h1 (ih (hv c hc))

/-- **Exhaustion.**  Locally nilpotent operators whose brackets are combinations of operators of
larger height annihilate every vector by all long enough words. -/
theorem exists_mem_annihilatedFiltration [Fintype κ] {N : κ → Module.End K W} {ht : κ → ℕ}
    (hbr : ∀ a b, N a * N b - N b * N a ∈
      Submodule.span K (N '' {c | ht a < ht c ∧ ht b < ht c}))
    (hnil : ∀ a v, ∃ m : ℕ, (N a ^ m) v = 0) (v : W) :
    ∃ j, v ∈ annihilatedFiltration N Set.univ j := by
  classical
  suffices key : ∀ s : Finset κ, (∀ x ∈ s, ∀ y, ht x < ht y → y ∈ s) →
      ∀ v, ∃ j, v ∈ annihilatedFiltration N (s : Set κ) j by
    simpa using key Finset.univ (by simp) v
  intro s
  induction s using Finset.induction_on_min_value ht with
  | empty => exact fun _ v => ⟨1, mem_annihilatedFiltration_succ.2 (by simp)⟩
  | insert a s ha hmin ih =>
    intro hup
    have hup' : ∀ x ∈ s, ∀ y, ht x < ht y → y ∈ s := fun x hx y hy =>
      (Finset.mem_insert.1 (hup x (Finset.mem_insert_of_mem hx) y hy)).resolve_left
        fun e => (e ▸ hmin x hx).not_gt hy
    have hbr' : ∀ c ∈ (s : Set κ), N c * N a - N a * N c ∈
        Submodule.span K (N '' (s : Set κ)) := fun c hc => by
      refine Submodule.span_mono (Set.image_mono ?_) (hbr c a)
      rintro b ⟨hcb, -⟩
      exact hup' c hc b hcb
    suffices key : ∀ k, ∀ v ∈ annihilatedFiltration N (s : Set κ) k,
        ∃ j, v ∈ annihilatedFiltration N ((insert a s : Finset κ) : Set κ) j by
      intro v
      obtain ⟨k, hk⟩ := ih hup' v
      exact key k v hk
    intro k
    induction k with
    | zero => exact fun v hv => ⟨0, hv⟩
    | succ k ihk =>
      intro v hv
      obtain ⟨p, hp⟩ := hnil a v
      induction p generalizing v with
      | zero => exact ⟨0, by rw [pow_zero, Module.End.one_apply] at hp; simp [hp]⟩
      | succ p ihp =>
        rw [pow_succ, Module.End.mul_apply] at hp
        have hj : ∀ c ∈ insert a s,
            ∃ j, N c v ∈ annihilatedFiltration N ((insert a s : Finset κ) : Set κ) j := by
          intro c hc
          rcases Finset.mem_insert.1 hc with rfl | hc
          · exact ihp _ (apply_mem_annihilatedFiltration hbr' hv) hp
          · exact ihk _ (mem_annihilatedFiltration_succ.1 hv c hc)
        choose f hf using hj
        refine ⟨(insert a s).attach.sup (fun c => f c.1 c.2) + 1,
          mem_annihilatedFiltration_succ.2 fun c hc => ?_⟩
        exact monotone_annihilatedFiltration N _
          (Finset.le_sup (f := fun c => f c.1 c.2) (Finset.mem_attach _ ⟨c, hc⟩)) (hf c hc)

open TensorContraction

/-- The filtration lowered by a map to tensors. -/
def loweredFiltration {R : Type*} [AddCommGroup R] [Module K R] (T : W →ₗ[K] R ⊗[K] W) :
    ℕ → Submodule K W
  | 0 => ⊥
  | j + 1 => (tensorFiltration R (loweredFiltration T j)).comap T

variable {R : Type*} [AddCommGroup R] [Module K R] {T : W →ₗ[K] R ⊗[K] W}

/-- The lowered filtration increases. -/
theorem monotone_loweredFiltration : Monotone (loweredFiltration T) := by
  refine monotone_nat_of_le_succ fun j => ?_
  induction j with
  | zero => exact bot_le
  | succ j ih => exact Submodule.comap_mono (tensorFiltration_mono ih)

/-- **The filtration of a twist.**  A map that is a sum of locally nilpotent operators with
coefficients, up to terms raising a finite filtration that the operators preserve, lowers an
exhaustive filtration. -/
theorem exists_loweredFiltration [Fintype κ] {N : κ → Module.End K W} {r : κ → R}
    {F : ℕ → Submodule K W} {m : ℕ} (hF0 : F 0 = ⊤) (hFm : F m = ⊥)
    (hNF : ∀ a i, ∀ w ∈ F i, N a w ∈ F i) (hN : ∀ w, ∃ j, w ∈ annihilatedFiltration N Set.univ j)
    (hT : ∀ i, ∀ w ∈ F i, T w - ∑ a, r a ⊗ₜ N a w ∈ tensorFiltration R (F (i + 1))) :
    ∃ G : ℕ → Submodule K W, G 0 = ⊥ ∧ Monotone G ∧ (∀ w, ∃ j, w ∈ G j) ∧
      ∀ j, ∀ w ∈ G (j + 1), T w ∈ tensorFiltration R (G j) := by
  refine ⟨loweredFiltration T, rfl, monotone_loweredFiltration, fun w => ?_, fun j w hw => hw⟩
  suffices key : ∀ l i, i + l = m → ∀ w ∈ F i, ∃ j, w ∈ loweredFiltration T j from
    key m 0 (Nat.zero_add m) w (hF0 ▸ Submodule.mem_top)
  intro l
  induction l with
  | zero =>
    intro i hi w hw
    rw [show i = m by omega, hFm, Submodule.mem_bot] at hw
    exact ⟨0, by rw [hw]; exact zero_mem _⟩
  | succ l ihl =>
    intro i hi
    have hlift : ∀ x ∈ tensorFiltration R (F (i + 1)),
        ∃ j, x ∈ tensorFiltration R (loweredFiltration T j) := by
      rintro _ ⟨y, rfl⟩
      induction y using TensorProduct.induction_on with
      | zero => exact ⟨0, by rw [map_zero]; exact zero_mem _⟩
      | tmul q u =>
        obtain ⟨j, hj⟩ := ihl (i + 1) (by omega) u u.2
        exact ⟨j, by rw [LinearMap.lTensor_tmul]; exact tmul_mem_tensorFiltration q hj⟩
      | add y z hy hz =>
        obtain ⟨j, hj⟩ := hy
        obtain ⟨k, hk⟩ := hz
        refine ⟨max j k, ?_⟩
        rw [map_add]
        exact add_mem (tensorFiltration_mono (monotone_loweredFiltration (le_max_left j k)) hj)
          (tensorFiltration_mono (monotone_loweredFiltration (le_max_right j k)) hk)
    suffices key' : ∀ k, ∀ w ∈ F i, w ∈ annihilatedFiltration N Set.univ k →
        ∃ j, w ∈ loweredFiltration T j from fun w hw => by
      obtain ⟨k, hk⟩ := hN w
      exact key' k w hw hk
    intro k
    induction k with
    | zero => exact fun w _ hk => ⟨0, hk⟩
    | succ k ihk =>
      intro w hw hk
      choose f hf using fun a => ihk (N a w) (hNF a i w hw)
        (mem_annihilatedFiltration_succ.1 hk a (Set.mem_univ a))
      obtain ⟨j, hj⟩ := hlift _ (hT i w hw)
      have hle : ∀ b ≤ max j (Finset.univ.sup f),
          loweredFiltration T b ≤ loweredFiltration T (max j (Finset.univ.sup f)) :=
        fun b hb => monotone_loweredFiltration hb
      refine ⟨max j (Finset.univ.sup f) + 1, ?_⟩
      show T w ∈ tensorFiltration R (loweredFiltration T (max j (Finset.univ.sup f)))
      rw [← sub_add_cancel (T w) (∑ a, r a ⊗ₜ N a w)]
      refine add_mem (tensorFiltration_mono (hle j (le_max_left _ _)) hj) (sum_mem fun a _ => ?_)
      exact tmul_mem_tensorFiltration _
        (hle (f a) ((Finset.le_sup (Finset.mem_univ a)).trans (le_max_right _ _)) (hf a))

end OblomkovRozansky
