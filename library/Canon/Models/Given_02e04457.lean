import Mathlib.Combinatorics.Quiver.ReflQuiver
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal


namespace Given_02e04457

namespace GivenExample

end GivenExample

namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Prism

variable {n : ℕ}

abbrev PS (n m : ℕ) : Type := (Δ[1] ⊗ Δ[n] : SSet.{0}) _⦋m⦌

abbrev res {m m' : ℕ} (φ : PS n m) (θ : ⦋m'⦌ ⟶ ⦋m⦌) : PS n m' :=
  (Δ[1] ⊗ Δ[n] : SSet.{0}).map θ.op φ

lemma res_fst {m m' : ℕ} (φ : PS n m) (θ : ⦋m'⦌ ⟶ ⦋m⦌) (t : Fin (m' + 1)) :
    (res φ θ).1 t = φ.1 (θ.toOrderHom t) := rfl

lemma res_snd {m m' : ℕ} (φ : PS n m) (θ : ⦋m'⦌ ⟶ ⦋m⦌) (t : Fin (m' + 1)) :
    (res φ θ).2 t = φ.2 (θ.toOrderHom t) := rfl

lemma res_res {m m' m'' : ℕ} (φ : PS n m) (θ : ⦋m'⦌ ⟶ ⦋m⦌) (θ' : ⦋m''⦌ ⟶ ⦋m'⦌) :
    res (res φ θ) θ' = res φ (θ' ≫ θ) := by
  simp only [res, op_comp, Functor.map_comp_apply]

lemma PS_ext {m : ℕ} (φ φ' : PS n m) (h1 : ∀ t, (φ.1 t : ℕ) = φ'.1 t)
    (h2 : ∀ t, (φ.2 t : ℕ) = φ'.2 t) : φ = φ' :=
  Prod.ext (DFunLike.ext _ _ (fun t => Fin.ext (h1 t))) (DFunLike.ext _ _ (fun t => Fin.ext (h2 t)))

noncomputable def sig (i : Fin (n + 1)) : PS n (n + 1) :=
  (stdSimplex.objMk₁ i.succ.castSucc, stdSimplex.objEquiv.symm (SimplexCategory.σ i))

lemma sig_fst_val (i : Fin (n + 1)) (v : Fin (n + 2)) :
    ((sig i).1 v : ℕ) = if (v : ℕ) ≤ i then 0 else 1 := by
  have h := stdSimplex.objMk₁_apply.{0} i.succ.castSucc v
  have h' : (sig i).1 v = if v.castSucc < i.succ.castSucc then 0 else 1 := h
  rw [h']
  by_cases hv : (v : ℕ) ≤ i
  · rw [if_pos (by simp [Fin.lt_def]; omega), if_pos hv]; rfl
  · rw [if_neg (by simp [Fin.lt_def]; omega), if_neg hv]; rfl

lemma sig_snd_val (i : Fin (n + 1)) (v : Fin (n + 2)) :
    ((sig i).2 v : ℕ) = if (v : ℕ) ≤ i then (v : ℕ) else v - 1 := by
  have h' : (sig i).2 v = i.predAbove v := rfl
  rw [h']
  by_cases hv : (v : ℕ) ≤ i
  · rw [if_pos hv, Fin.predAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; rfl
  · rw [if_neg hv, Fin.predAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]; simp

lemma fin2_val (x : Fin 2) : (x : ℕ) = 0 ∨ (x : ℕ) = 1 := by omega

lemma PS_mono1 {m : ℕ} (φ : PS n m) {s t : Fin (m + 1)} (h : s ≤ t) : (φ.1 s : ℕ) ≤ φ.1 t :=
  stdSimplex.monotone_apply φ.1 h

lemma PS_mono2 {m : ℕ} (φ : PS n m) {s t : Fin (m + 1)} (h : s ≤ t) : (φ.2 s : ℕ) ≤ φ.2 t :=
  stdSimplex.monotone_apply φ.2 h

noncomputable def sumHom {m : ℕ} (φ : PS n m) : ⦋m⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun t => ⟨(φ.2 t : ℕ) + (φ.1 t : ℕ), by
        have := fin2_val (φ.1 t); have := (φ.2 t).isLt; show _ < n + 1 + 1; omega⟩
      monotone' := fun s t h => by
        have h1 := PS_mono1 φ h
        have h2 := PS_mono2 φ h
        simp only [Fin.mk_le_mk]; omega }

lemma sumHom_val {m : ℕ} (φ : PS n m) (t : Fin (m + 1)) :
    ((sumHom φ).toOrderHom t : ℕ) = (φ.2 t : ℕ) + (φ.1 t : ℕ) := rfl

lemma sumHom_res {m m' : ℕ} (φ : PS n m) (θ : ⦋m'⦌ ⟶ ⦋m⦌) :
    sumHom (res φ θ) = θ ≫ sumHom φ := by
  ext t : 3
  rfl

def Valid {m : ℕ} (φ : PS n m) (i : Fin (n + 1)) : Prop :=
  ∀ t, ((φ.1 t : ℕ) = 0 → (φ.2 t : ℕ) ≤ i) ∧ ((φ.1 t : ℕ) = 1 → (i : ℕ) ≤ φ.2 t)

lemma Valid.res {m m' : ℕ} {φ : PS n m} {i : Fin (n + 1)} (h : Valid φ i) (θ : ⦋m'⦌ ⟶ ⦋m⦌) :
    Valid (res φ θ) i := fun t => h (θ.toOrderHom t)

lemma valid_res_sumHom {m : ℕ} {φ : PS n m} {i : Fin (n + 1)} (h : Valid φ i) :
    res (sig i) (sumHom φ) = φ := by
  apply PS_ext
  · intro t
    rw [res_fst, sig_fst_val, sumHom_val]
    have := fin2_val (φ.1 t); have := h t
    split_ifs <;> omega
  · intro t
    rw [res_snd, sig_snd_val, sumHom_val]
    have := fin2_val (φ.1 t); have := h t
    split_ifs <;> omega

lemma exists_valid {m : ℕ} (φ : PS n m) : ∃ i, Valid φ i := by
  by_cases h : ∃ t, (φ.1 t : ℕ) = 1
  · obtain ⟨t₁, ht₁, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin (m + 1)))
      {t | (φ.1 t : ℕ) = 1} h
    refine ⟨φ.2 t₁, fun t => ⟨fun h0 => ?_, fun h1 => ?_⟩⟩
    · by_cases htt : t ≤ t₁
      · exact PS_mono2 φ htt
      · have := PS_mono1 φ (le_of_not_ge htt)
        have ht₁' : (φ.1 t₁ : ℕ) = 1 := ht₁
        omega
    · exact PS_mono2 φ (not_lt.mp (hmin t h1))
  · refine ⟨Fin.last n, fun t => ⟨fun _ => ?_, fun h1 => (h ⟨t, h1⟩).elim⟩⟩
    have := (φ.2 t).isLt; simp only [Fin.val_last]; omega

end Prism
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Prism2

variable {n : ℕ}

def InP {m : ℕ} (φ : PS n m) : Prop :=
  φ.2 ∈ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).obj _ ∨ ∀ t, (φ.1 t : ℕ) = 1

lemma InP.res {m m' : ℕ} {φ : PS n m} (h : InP φ) (θ : ⦋m'⦌ ⟶ ⦋m⦌) : InP (res φ θ) := by
  rcases h with h | h
  · exact Or.inl ((∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).map θ.op h)
  · exact Or.inr fun t => h _

lemma inP_of_miss {m : ℕ} (j : Fin (n + 1)) (ψ : ⦋m⦌ ⟶ ⦋n + 1⦌) (v : ℕ) (hv : v ≤ n)
    (h : ∀ t, ((sig j).2 (ψ.toOrderHom t) : ℕ) ≠ v) : InP (res (sig j) ψ) :=
  Or.inl ((mem_boundary_iff_notMem_range _).2 ⟨⟨v, by omega⟩, fun ⟨t, ht⟩ =>
    h t (by rw [← res_snd]; exact congrArg Fin.val ht)⟩)

lemma inP_crit {m : ℕ} (j : Fin (n + 1)) (ψ : ⦋m⦌ ⟶ ⦋n + 1⦌) (l : Fin (n + 2))
    (hl : (l : ℕ) ≠ j + 1) (hm : ∀ t, ψ.toOrderHom t ≠ l)
    (h3 : (l : ℕ) ≠ j ∨ (j : ℕ) = 0 ∨ ∀ t, (ψ.toOrderHom t : ℕ) ≠ j + 1) :
    InP (res (sig j) ψ) := by
  have hm' : ∀ t, (ψ.toOrderHom t : ℕ) ≠ l := fun t h => hm t (Fin.ext h)
  have hlt := l.isLt
  by_cases hlj : (l : ℕ) = j
  · rcases h3 with h3 | h3 | h3
    · exact (h3 hlj).elim
    · refine Or.inr fun t => ?_
      rw [res_fst, sig_fst_val]
      have := hm' t
      split_ifs <;> omega
    · refine inP_of_miss j ψ j (by omega) fun t => ?_
      rw [sig_snd_val]
      have := hm' t; have := h3 t
      split_ifs <;> omega
  · refine inP_of_miss j ψ (if (l : ℕ) < j then l else l - 1) (by split_ifs <;> omega) fun t => ?_
    rw [sig_snd_val]
    have := hm' t
    split_ifs <;> omega

lemma miss_of_inP {m : ℕ} (j : Fin (n + 1)) (ψ : ⦋m⦌ ⟶ ⦋n + 1⦌) (h : InP (res (sig j) ψ)) :
    ∃ l : Fin (n + 2), (l : ℕ) ≠ j + 1 ∧ ∀ t, ψ.toOrderHom t ≠ l := by
  rcases h with h | h
  · obtain ⟨v, hv⟩ := (mem_boundary_iff_notMem_range _).1 h
    have hvl := v.isLt
    refine ⟨⟨if (v : ℕ) ≤ j then v else v + 1, by split_ifs <;> omega⟩, by
      simp only; split_ifs <;> omega, fun t ht => hv ⟨t, Fin.ext ?_⟩⟩
    have h1 : (ψ.toOrderHom t : ℕ) = if (v : ℕ) ≤ j then (v : ℕ) else v + 1 := congrArg Fin.val ht
    rw [res_snd, sig_snd_val]
    split_ifs at h1 ⊢ <;> omega
  · refine ⟨0, by simp, fun t ht => ?_⟩
    have h1 := h t
    rw [res_fst, sig_fst_val, ht] at h1
    simp at h1

lemma sig_shared {m : ℕ} (j : ℕ) (hj : j + 1 < n + 1) (ψ : ⦋m⦌ ⟶ ⦋n + 1⦌)
    (hm : ∀ t, (ψ.toOrderHom t : ℕ) ≠ j + 1) :
    res (sig ⟨j, by omega⟩) ψ = res (sig ⟨j + 1, hj⟩) ψ := by
  apply PS_ext
  · intro t
    rw [res_fst, res_fst, sig_fst_val, sig_fst_val]
    have := hm t
    simp only; split_ifs <;> omega
  · intro t
    rw [res_snd, res_snd, sig_snd_val, sig_snd_val]
    have := hm t
    simp only; split_ifs <;> omega

end Prism2
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Prism3

variable {n : ℕ} {K : SSet.{0}}

noncomputable def at1 {Y : SSet.{0}} : Y ⟶ Δ[1] ⊗ Y :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Y)

lemma at1_app_snd {Y : SSet.{0}} {m : SimplexCategoryᵒᵖ} (y : Y.obj m) : (at1.app _ y).2 = y := rfl

lemma at1_app_fst {Y : SSet.{0}} {m : ℕ} (y : Y _⦋m⦌) (t : Fin (m + 1)) :
    ((at1.app _ y).1 t : ℕ) = 1 := rfl

open Classical in
noncomputable def fP (u : Δ[1] ⊗ (∂Δ[n] : SSet.{0}) ⟶ K) (b : Δ[n] ⟶ K) {m : ℕ} (φ : PS n m) :
    K _⦋m⦌ :=
  if h : φ.2 ∈ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).obj _ then
    u.app (op ⦋m⦌) ((φ.1, ⟨φ.2, h⟩) : (Δ[1] ⊗ (∂Δ[n] : SSet.{0})).obj (op ⦋m⦌))
  else b.app _ φ.2

lemma fP_pos (u : Δ[1] ⊗ (∂Δ[n] : SSet.{0}) ⟶ K) (b : Δ[n] ⟶ K) {m : ℕ} (φ : PS n m)
    (h : φ.2 ∈ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).obj _) :
    fP u b φ = u.app (op ⦋m⦌) ((φ.1, ⟨φ.2, h⟩) : (Δ[1] ⊗ (∂Δ[n] : SSet.{0})).obj (op ⦋m⦌)) :=
  dif_pos h

lemma fP_neg (u : Δ[1] ⊗ (∂Δ[n] : SSet.{0}) ⟶ K) (b : Δ[n] ⟶ K) {m : ℕ} (φ : PS n m)
    (h : φ.2 ∉ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).obj _) :
    fP u b φ = b.app _ φ.2 :=
  dif_neg h

lemma fP_nat (u : Δ[1] ⊗ (∂Δ[n] : SSet.{0}) ⟶ K) (b : Δ[n] ⟶ K)
    (hc : at1 ≫ u = (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι ≫ b)
    {m m' : ℕ} (φ : PS n m) (hφ : InP φ) (θ : ⦋m'⦌ ⟶ ⦋m⦌) :
    fP u b (res φ θ) = K.map θ.op (fP u b φ) := by
  by_cases h : φ.2 ∈ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).obj _
  · have h' : (res φ θ).2 ∈ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).obj _ :=
      (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).map θ.op h
    rw [fP_pos u b _ h', fP_pos u b _ h]
    exact ConcreteCategory.congr_hom (u.naturality θ.op)
      ((φ.1, ⟨φ.2, h⟩) : (Δ[1] ⊗ (∂Δ[n] : SSet.{0})).obj (op ⦋m⦌))
  · have h1 : ∀ t, (φ.1 t : ℕ) = 1 := hφ.resolve_left h
    rw [fP_neg u b _ h]
    by_cases h' : (res φ θ).2 ∈ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).obj _
    · rw [fP_pos u b _ h']
      have e1 : (((res φ θ).1, ⟨(res φ θ).2, h'⟩) :
          (Δ[1] ⊗ (∂Δ[n] : SSet.{0})).obj (op ⦋m'⦌)) =
          (at1 (Y := (∂Δ[n] : SSet.{0}))).app (op ⦋m'⦌) ⟨(res φ θ).2, h'⟩ :=
        Prod.ext (DFunLike.ext _ _ fun t => Fin.ext ((h1 _).trans
          (at1_app_fst (Y := (∂Δ[n] : SSet.{0})) ⟨(res φ θ).2, h'⟩ t).symm)) rfl
      rw [e1]
      have e2 := ConcreteCategory.congr_hom (congrArg (fun f => f.app (op ⦋m'⦌)) hc)
        ⟨(res φ θ).2, h'⟩
      refine e2.trans ?_
      exact ConcreteCategory.congr_hom (b.naturality θ.op) φ.2
    · rw [fP_neg u b _ h']
      exact ConcreteCategory.congr_hom (b.naturality θ.op) φ.2

def HF (K : SSet.{0}) : Prop :=
  ∀ {N : ℕ} (i : Fin (N + 2)) (g : Fin (N + 2) → K _⦋N⦌),
    (∀ (l k : Fin (N + 2)), l < k → l ≠ i → k ≠ i → ∀ {m : ℕ} (θ₁ θ₂ : ⦋m⦌ ⟶ ⦋N⦌),
      θ₁ ≫ SimplexCategory.δ l = θ₂ ≫ SimplexCategory.δ k →
      K.map θ₁.op (g l) = K.map θ₂.op (g k)) →
    ∃ x : K _⦋N + 1⦌, ∀ l, l ≠ i → K.map (SimplexCategory.δ l).op x = g l

lemma hornFill [KanComplex K] : HF K := by
  intro N i g hg
  have hK : KanComplex K := inferInstance
  rw [KanComplex.iff] at hK
  obtain ⟨φ, hφ⟩ := hK (n := N) (i := i) (fun l _ => yonedaEquiv.symm (g l)) (by
    cases N with
    | zero => simp
    | succ N =>
      rw [horn.isCompatible_iff]
      intro l k hl hk hlk
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
      refine congrArg _ (hg l k hlk hl hk _ _ ?_)
      have := SimplexCategory.δ_comp_δ (i := l.castPred (Fin.ne_last_of_lt hlk))
        (j := k.pred (Fin.ne_zero_of_lt hlk)) (by
          rw [Fin.le_def]; have := Fin.lt_def.1 hlk; simp; omega)
      simpa using this.symm)
  refine ⟨yonedaEquiv φ, fun l hl => ?_⟩
  have h := congrArg yonedaEquiv (hφ l hl)
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h
  exact h

end Prism3
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Prism4

variable {n : ℕ} {K : SSet.{0}}

lemma δ_miss {m N : ℕ} (l : Fin (N + 2)) (θ : ⦋m⦌ ⟶ ⦋N⦌) (t : Fin (m + 1)) :
    (θ ≫ SimplexCategory.δ l).toOrderHom t ≠ l :=
  Fin.succAbove_ne l _

def Inv1 (u : Δ[1] ⊗ (∂Δ[n] : SSet.{0}) ⟶ K) (b : Δ[n] ⟶ K) (x : ℕ → K _⦋n + 1⦌)
    (j : Fin (n + 1)) : Prop :=
  ∀ {m : ℕ} (ψ : ⦋m⦌ ⟶ ⦋n + 1⦌), InP (res (sig j) ψ) →
    K.map ψ.op (x j) = fP u b (res (sig j) ψ)

lemma prism_step (hK : HF K) (u : Δ[1] ⊗ (∂Δ[n] : SSet.{0}) ⟶ K) (b : Δ[n] ⟶ K)
    (hc : at1 ≫ u = (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι ≫ b)
    (N : ℕ) (hN : N < n + 1) (x : ℕ → K _⦋n + 1⦌)
    (h1 : ∀ j : Fin (n + 1), (j : ℕ) < N → Inv1 u b x j) :
    ∃ y : K _⦋n + 1⦌,
      (∀ {m : ℕ} (ψ : ⦋m⦌ ⟶ ⦋n + 1⦌), InP (res (sig ⟨N, hN⟩) ψ) →
        K.map ψ.op y = fP u b (res (sig ⟨N, hN⟩) ψ)) ∧
      (0 < N → K.map (SimplexCategory.δ ⟨N, by omega⟩).op (x (N - 1)) =
        K.map (SimplexCategory.δ ⟨N, by omega⟩).op y) := by
  classical
  let j : Fin (n + 1) := ⟨N, hN⟩
  let g : Fin (n + 2) → K _⦋n⦌ := fun l =>
    if (l : ℕ) = N ∧ 0 < N then K.map (SimplexCategory.δ l).op (x (N - 1))
    else fP u b (res (sig j) (SimplexCategory.δ l))
  have V : ∀ l : Fin (n + 2), (l : ℕ) ≠ N + 1 → ∀ {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌),
      InP (res (sig j) (θ ≫ SimplexCategory.δ l)) →
      K.map θ.op (g l) = fP u b (res (sig j) (θ ≫ SimplexCategory.δ l)) := by
    intro l hl m θ hP
    by_cases hcase : (l : ℕ) = N ∧ 0 < N
    · have hsh : res (sig ⟨N - 1, by omega⟩) (θ ≫ SimplexCategory.δ l) =
          res (sig j) (θ ≫ SimplexCategory.δ l) := by
        have := sig_shared (n := n) (N - 1) (by omega) (θ ≫ SimplexCategory.δ l) (fun t ht =>
          δ_miss l θ t (Fin.ext (by omega)))
        convert this using 3
        exact Fin.ext (by simp [j]; omega)
      have hI := h1 ⟨N - 1, by omega⟩ (by simp; omega) (θ ≫ SimplexCategory.δ l)
        (by rw [hsh]; exact hP)
      rw [hsh] at hI
      rw [← hI]
      simp only [g, if_pos hcase, op_comp, Functor.map_comp_apply]
    · have hP0 : InP (res (sig j) (SimplexCategory.δ l)) :=
        inP_crit j (SimplexCategory.δ l) l hl (fun t => δ_miss l (𝟙 _) t) (by
          by_cases hlN : (l : ℕ) = N
          · exact Or.inr (Or.inl (by simp [j]; omega))
          · exact Or.inl hlN)
      have := fP_nat u b hc _ hP0 θ
      rw [res_res] at this
      rw [this]
      simp only [g, if_neg hcase]
  obtain ⟨y, hy⟩ := hK (N := n) ⟨N + 1, by omega⟩ g (by
    intro l k hlk hl hk m θ₁ θ₂ hθ
    have hl' : (l : ℕ) ≠ N + 1 := fun h => hl (Fin.ext h)
    have hk' : (k : ℕ) ≠ N + 1 := fun h => hk (Fin.ext h)
    have hlk' : (l : ℕ) < k := hlk
    have hP : InP (res (sig j) (θ₁ ≫ SimplexCategory.δ l)) := by
      by_cases hlN : (l : ℕ) = N
      · rw [hθ]
        exact inP_crit j _ k hk' (fun t => δ_miss k θ₂ t) (Or.inl (by show (k : ℕ) ≠ N; omega))
      · exact inP_crit j _ l hl' (fun t => δ_miss l θ₁ t) (Or.inl hlN)
    rw [V l hl' θ₁ hP, V k hk' θ₂ (hθ ▸ hP), hθ])
  refine ⟨y, fun {m} ψ hP => ?_, fun hN0 => ?_⟩
  · obtain ⟨l, hl, hm⟩ := miss_of_inP ⟨N, hN⟩ ψ hP
    obtain ⟨θ, rfl⟩ : ∃ θ, θ ≫ SimplexCategory.δ l = ψ :=
      ⟨SimplexCategory.factor_δ ψ l, SimplexCategory.factor_δ_spec ψ l hm⟩
    rw [← V l hl θ hP, ← hy l (fun h => hl (by rw [h]))]
    simp only [op_comp, Functor.map_comp_apply]
  · rw [hy ⟨N, by omega⟩ (fun h => by simpa using congrArg Fin.val h)]
    simp only [g, if_pos (⟨rfl, hN0⟩ : N = N ∧ 0 < N)]

lemma prism_family (hK : HF K) (u : Δ[1] ⊗ (∂Δ[n] : SSet.{0}) ⟶ K) (b : Δ[n] ⟶ K)
    (hc : at1 ≫ u = (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι ≫ b) :
    ∀ N, N ≤ n + 1 → ∃ x : ℕ → K _⦋n + 1⦌, (∀ j : Fin (n + 1), (j : ℕ) < N → Inv1 u b x j) ∧
      (∀ j (_ : j + 1 < N) (hj' : j + 1 < n + 2),
        K.map (SimplexCategory.δ ⟨j + 1, hj'⟩).op (x j) =
        K.map (SimplexCategory.δ ⟨j + 1, hj'⟩).op (x (j + 1))) := by
  intro N
  induction N with
  | zero => exact fun _ => ⟨fun _ => K.map (SimplexCategory.const _ _ 0).op
      (b.app _ (stdSimplex.obj₀Equiv.symm 0)), fun j hj => by omega, fun j hj => by omega⟩
  | succ N ih =>
    intro hN
    obtain ⟨x, hx1, hx2⟩ := ih (by omega)
    obtain ⟨y, hy1, hy2⟩ := prism_step hK u b hc N (by omega) x hx1
    refine ⟨Function.update x N y, fun j hj => ?_, fun j hj hj' => ?_⟩
    · by_cases hjN : (j : ℕ) = N
      · obtain ⟨jv, hjv⟩ := j
        simp only at hjN
        subst hjN
        intro ψ hP
        rw [Function.update_self]
        exact hy1 ψ hP
      · intro ψ hP
        rw [Function.update_of_ne hjN]
        exact hx1 j (by omega) ψ hP
    · by_cases hjN : j + 1 = N
      · subst hjN
        rw [Function.update_self, Function.update_of_ne (by omega)]
        have := hy2 (by omega)
        simpa using this
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hx2 j (by omega) hj'

end Prism4
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Prism5

variable {n : ℕ} {K : SSet.{0}}

lemma prism_indep (x : ℕ → K _⦋n + 1⦌)
    (hx2 : ∀ j (_ : j + 1 < n + 1) (hj' : j + 1 < n + 2),
        K.map (SimplexCategory.δ ⟨j + 1, hj'⟩).op (x j) =
        K.map (SimplexCategory.δ ⟨j + 1, hj'⟩).op (x (j + 1)))
    {m : ℕ} (φ : PS n m) : ∀ (d i i' : ℕ) (hi : i < n + 1) (hi' : i' < n + 1), i + d = i' →
      Valid φ ⟨i, hi⟩ → Valid φ ⟨i', hi'⟩ →
      K.map (sumHom φ).op (x i) = K.map (sumHom φ).op (x i') := by
  intro d
  induction d with
  | zero => intro i i' hi hi' h _ _; obtain rfl : i = i' := by omega
            rfl
  | succ d ih =>
    intro i i' hi hi' h hv hv'
    have hv1 : Valid φ ⟨i + 1, by omega⟩ := fun t => ⟨fun h0 => by
      have := (hv t).1 h0; simp only at this ⊢; omega, fun h1 => by
      have := (hv' t).2 h1; simp only at this ⊢; omega⟩
    rw [← ih (i + 1) i' (by omega) hi' (by omega) hv1 hv']
    have hm : ∀ t, (sumHom φ).toOrderHom t ≠ (⟨i + 1, by omega⟩ : Fin (n + 2)) := by
      intro t ht
      have h1 := congrArg Fin.val ht
      rw [sumHom_val] at h1
      have := fin2_val (φ.1 t); have := (hv t).1; have := (hv1 t).2
      simp only at *
      omega
    rw [← SimplexCategory.factor_δ_spec (sumHom φ) _ hm]
    simp only [op_comp, Functor.map_comp_apply]
    rw [hx2 i (by omega) (by omega)]

theorem prism (hK : HF K) (u : Δ[1] ⊗ (∂Δ[n] : SSet.{0}) ⟶ K) (b : Δ[n] ⟶ K)
    (hc : at1 ≫ u = (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι ≫ b) :
    ∃ F : Δ[1] ⊗ Δ[n] ⟶ K,
      Δ[1] ◁ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι ≫ F = u ∧ at1 ≫ F = b := by
  obtain ⟨x, hx1, hx2⟩ := prism_family hK u b hc (n + 1) le_rfl
  have indep : ∀ {m : ℕ} (φ : PS n m) (i i' : Fin (n + 1)), Valid φ i → Valid φ i' →
      K.map (sumHom φ).op (x i) = K.map (sumHom φ).op (x i') := by
    intro m φ i i' hv hv'
    rcases le_total (i : ℕ) i' with h | h
    · exact prism_indep x hx2 φ (i' - i) i i' i.isLt i'.isLt (by omega) hv hv'
    · exact (prism_indep x hx2 φ (i - i') i' i i'.isLt i.isLt (by omega) hv' hv).symm
  let idx : ∀ {m : ℕ}, PS n m → Fin (n + 1) := fun φ => (exists_valid φ).choose
  have hidx : ∀ {m : ℕ} (φ : PS n m), Valid φ (idx φ) := fun φ => (exists_valid φ).choose_spec
  let F : Δ[1] ⊗ Δ[n] ⟶ K :=
    { app := fun Δ => TypeCat.ofHom (fun φ => K.map (sumHom (m := Δ.unop.len) φ).op (x (idx φ)))
      naturality := by
        intro Δ Δ' θ
        ext φ
        change K.map (sumHom (res (m := Δ.unop.len) φ θ.unop)).op (x (idx (res φ θ.unop))) =
          K.map θ (K.map (sumHom (m := Δ.unop.len) φ).op (x (idx φ)))
        rw [indep _ _ (idx φ) (hidx _) ((hidx φ).res θ.unop), sumHom_res]
        simp only [op_comp, Functor.map_comp_apply]
        rfl }
  have hF : ∀ {m : ℕ} (φ : PS n m), InP φ → F.app (op ⦋m⦌) φ = fP u b φ := by
    intro m φ hP
    change K.map (sumHom φ).op (x (idx φ)) = _
    have h := hx1 (idx φ) (idx φ).isLt (sumHom φ) (by rw [valid_res_sumHom (hidx φ)]; exact hP)
    rw [valid_res_sumHom (hidx φ)] at h
    exact h
  refine ⟨F, ?_, ?_⟩
  · ext Δ ⟨e, ⟨a, ha⟩⟩
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ m => ?_
    exact (hF (m := m) (e, a) (Or.inl ha)).trans (fP_pos u b (m := m) (e, a) ha)
  · ext Δ a
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ m => ?_
    refine (hF (m := m) (at1.app _ a) (Or.inr fun t => at1_app_fst a t)).trans ?_
    by_cases ha : a ∈ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).obj _
    · rw [fP_pos u b _ ha]
      exact ConcreteCategory.congr_hom (congrArg (fun f => f.app (op ⦋m⦌)) hc) ⟨a, ha⟩
    · exact fP_neg u b _ ha

end Prism5
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section OpDual

variable {K : SSet.{0}}

lemma op_map_eq (K : SSet.{0}) {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (x : K _⦋m⦌) :
    K.op.map θ.op x = K.map (SimplexCategory.rev.map θ).op x := rfl

lemma HF.op (hK : HF K) : HF K.op := by
  intro N i g hg
  obtain ⟨x, hx⟩ := hK (N := N) i.rev (fun l => g l.rev) (by
    intro l k hlk hl hk m θ₁ θ₂ hθ
    have h := hg k.rev l.rev (Fin.rev_lt_rev.2 hlk) (fun h => hk (by rw [← Fin.rev_rev k, h]))
      (fun h => hl (by rw [← Fin.rev_rev l, h]))
      (SimplexCategory.rev.map θ₂) (SimplexCategory.rev.map θ₁) (by
        rw [← SimplexCategory.rev_map_δ, ← SimplexCategory.rev_map_δ, ← Functor.map_comp,
          ← Functor.map_comp, hθ])
    have h' : K.map (SimplexCategory.rev.map (SimplexCategory.rev.map θ₂)).op (g k.rev) =
        K.map (SimplexCategory.rev.map (SimplexCategory.rev.map θ₁)).op (g l.rev) := h
    rw [SimplexCategory.rev_map_rev_map, SimplexCategory.rev_map_rev_map] at h'
    exact h'.symm)
  refine ⟨x, fun l hl => ?_⟩
  have h1 := hx l.rev (fun h => hl (by rw [← Fin.rev_rev l, h, Fin.rev_rev]))
  simp only [Fin.rev_rev] at h1
  have h2 : K.map (SimplexCategory.rev.map (SimplexCategory.δ l)).op x = g l := by
    rw [SimplexCategory.rev_map_δ]; exact h1
  exact h2

end OpDual
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Prism0

variable {n : ℕ} {K : SSet.{0}}

noncomputable def at0 {Y : SSet.{0}} : Y ⟶ Δ[1] ⊗ Y :=
  CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Y)

lemma at0_app_fst {Y : SSet.{0}} {m : ℕ} (y : Y _⦋m⦌) (t : Fin (m + 1)) :
    ((at0.app _ y).1 t : ℕ) = 0 := rfl

noncomputable def flipS {k m : ℕ} (x : (Δ[k] : SSet.{0}) _⦋m⦌) : (Δ[k] : SSet.{0}) _⦋m⦌ :=
  stdSimplex.objMk ⟨fun t => (x t.rev).rev, fun _ _ h =>
    Fin.rev_le_rev.2 (stdSimplex.monotone_apply x (Fin.rev_le_rev.2 h))⟩

lemma flipS_apply {k m : ℕ} (x : (Δ[k] : SSet.{0}) _⦋m⦌) (t : Fin (m + 1)) :
    flipS x t = (x t.rev).rev := rfl

lemma flipS_flipS {k m : ℕ} (x : (Δ[k] : SSet.{0}) _⦋m⦌) : flipS (flipS x) = x :=
  DFunLike.ext _ _ fun t => by rw [flipS_apply, flipS_apply, Fin.rev_rev, Fin.rev_rev]

lemma flipS_map {k m m' : ℕ} (x : (Δ[k] : SSet.{0}) _⦋m⦌) (θ : ⦋m'⦌ ⟶ ⦋m⦌) :
    flipS ((Δ[k] : SSet.{0}).map θ.op x) =
      (Δ[k] : SSet.{0}).map (SimplexCategory.rev.map θ).op (flipS x) :=
  DFunLike.ext _ _ fun t => by
    show (x (θ.toOrderHom t.rev)).rev = (x ((SimplexCategory.rev.map θ).toOrderHom t).rev).rev
    rw [SimplexCategory.rev_map_apply, Fin.rev_rev]

lemma flipS_mem_boundary {m : ℕ} (a : (Δ[n] : SSet.{0}) _⦋m⦌)
    (ha : a ∈ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).obj _) :
    flipS a ∈ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).obj _ := by
  rw [mem_boundary_iff_notMem_range] at ha ⊢
  obtain ⟨j, hj⟩ := ha
  exact ⟨j.rev, fun ⟨t, ht⟩ => hj ⟨t.rev, by rw [flipS_apply] at ht; rw [← Fin.rev_rev j, ← ht,
    Fin.rev_rev]⟩⟩

noncomputable def flipP {m : ℕ} (p : PS n m) : PS n m := (flipS p.1, flipS p.2)

lemma flipP_flipP {m : ℕ} (p : PS n m) : flipP (flipP p) = p :=
  Prod.ext (flipS_flipS _) (flipS_flipS _)

lemma flipP_res {m m' : ℕ} (p : PS n m) (θ : ⦋m'⦌ ⟶ ⦋m⦌) :
    flipP (res p θ) = res (flipP p) (SimplexCategory.rev.map θ) :=
  Prod.ext (flipS_map _ _) (flipS_map _ _)

theorem prism0 (hK : HF K) (u : Δ[1] ⊗ (∂Δ[n] : SSet.{0}) ⟶ K) (b : Δ[n] ⟶ K)
    (hc : at0 ≫ u = (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι ≫ b) :
    ∃ F : Δ[1] ⊗ Δ[n] ⟶ K,
      Δ[1] ◁ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι ≫ F = u ∧ at0 ≫ F = b := by
  let u' : Δ[1] ⊗ (∂Δ[n] : SSet.{0}) ⟶ K.op :=
    { app := fun Δ => TypeCat.ofHom (fun p => u.app Δ
        ((flipS (m := Δ.unop.len) p.1, ⟨flipS (m := Δ.unop.len) p.2.1,
          flipS_mem_boundary _ p.2.2⟩) : (Δ[1] ⊗ (∂Δ[n] : SSet.{0})).obj Δ))
      naturality := by
        intro Δ Δ' θ
        ext p
        induction Δ using Opposite.rec with | _ Δ => ?_
        induction Δ using SimplexCategory.rec with | _ m => ?_
        induction Δ' using Opposite.rec with | _ Δ' => ?_
        induction Δ' using SimplexCategory.rec with | _ m' => ?_
        obtain ⟨e, a, ha⟩ := p
        have h := ConcreteCategory.congr_hom (u.naturality (SimplexCategory.rev.map θ.unop).op)
          ((flipS e, ⟨flipS a, flipS_mem_boundary _ ha⟩) :
            (Δ[1] ⊗ (∂Δ[n] : SSet.{0})).obj (op ⦋m⦌))
        refine Eq.trans ?_ h
        change u.app _ _ = u.app _ _
        congr 1
        exact Prod.ext (flipS_map e θ.unop) (Subtype.ext (flipS_map a θ.unop)) }
  let b' : Δ[n] ⟶ K.op :=
    { app := fun Δ => TypeCat.ofHom (fun a => b.app Δ (flipS (m := Δ.unop.len) a))
      naturality := by
        intro Δ Δ' θ
        ext a
        induction Δ using Opposite.rec with | _ Δ => ?_
        induction Δ using SimplexCategory.rec with | _ m => ?_
        induction Δ' using Opposite.rec with | _ Δ' => ?_
        induction Δ' using SimplexCategory.rec with | _ m' => ?_
        have h := ConcreteCategory.congr_hom (b.naturality (SimplexCategory.rev.map θ.unop).op)
          (flipS a)
        refine Eq.trans ?_ h
        change b.app _ _ = b.app _ _
        congr 1
        exact flipS_map a θ.unop }
  have hc' : at1 ≫ u' = (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι ≫ b' := by
    ext Δ a
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ m => ?_
    obtain ⟨a, ha⟩ := a
    have h := ConcreteCategory.congr_hom (congrArg (fun f => f.app (op ⦋m⦌)) hc)
      ⟨flipS a, flipS_mem_boundary _ ha⟩
    refine Eq.trans ?_ h
    change u.app _ _ = u.app _ _
    congr 1
  obtain ⟨F', hF1, hF2⟩ := prism hK.op u' b' hc'
  let F : Δ[1] ⊗ Δ[n] ⟶ K :=
    { app := fun Δ => TypeCat.ofHom (fun p => F'.app Δ (flipP (m := Δ.unop.len) p))
      naturality := by
        intro Δ Δ' θ
        ext p
        induction Δ using Opposite.rec with | _ Δ => ?_
        induction Δ using SimplexCategory.rec with | _ m => ?_
        induction Δ' using Opposite.rec with | _ Δ' => ?_
        induction Δ' using SimplexCategory.rec with | _ m' => ?_
        have h := ConcreteCategory.congr_hom (F'.naturality (SimplexCategory.rev.map θ.unop).op)
          (flipP p)
        have e : flipP (res p θ.unop) = res (flipP p) (SimplexCategory.rev.map θ.unop) :=
          flipP_res p θ.unop
        change F'.app _ (flipP (res p θ.unop)) = K.map θ.unop.op (F'.app _ (flipP p))
        rw [e]
        refine h.trans ?_
        change K.map (SimplexCategory.rev.map (SimplexCategory.rev.map θ.unop)).op _ = _
        rw [SimplexCategory.rev_map_rev_map]
        rfl }
  refine ⟨F, ?_, ?_⟩
  · ext Δ p
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ m => ?_
    obtain ⟨e, a, ha⟩ := p
    have h : (Δ[1] ◁ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι ≫ F').app (op ⦋m⦌)
        ((flipS e, ⟨flipS a, flipS_mem_boundary _ ha⟩) :
          (Δ[1] ⊗ (∂Δ[n] : SSet.{0})).obj (op ⦋m⦌)) = u'.app (op ⦋m⦌)
        ((flipS e, ⟨flipS a, flipS_mem_boundary _ ha⟩) :
          (Δ[1] ⊗ (∂Δ[n] : SSet.{0})).obj (op ⦋m⦌)) := by rw [hF1]
    refine h.trans ?_
    change u.app _ _ = u.app _ _
    congr 1
    exact Prod.ext (flipS_flipS e) (Subtype.ext (flipS_flipS a))
  · ext Δ a
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ m => ?_
    have h : (at1 ≫ F').app (op ⦋m⦌) (flipS a) = b'.app (op ⦋m⦌) (flipS a) := by rw [hF2]
    have e : flipP (at0.app (op ⦋m⦌) a) = at1.app (op ⦋m⦌) (flipS a) :=
      Prod.ext (DFunLike.ext _ _ fun t => rfl) rfl
    change F'.app _ (flipP (at0.app (op ⦋m⦌) a)) = _
    rw [e]
    refine h.trans ?_
    change b.app _ (flipS (flipS a)) = _
    rw [flipS_flipS]
    rfl

end Prism0
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section HEP

variable {K : SSet.{0}}

lemma hep_left (a : ∀ {Y : SSet.{0}}, Y ⟶ Δ[1] ⊗ Y)
    (ha : ∀ {Y Y' : SSet.{0}} (f : Y ⟶ Y'), f ≫ a = a ≫ Δ[1] ◁ f)
    (hP : ∀ (n : ℕ) (u : Δ[1] ⊗ (∂Δ[n] : SSet.{0}) ⟶ K) (b : Δ[n] ⟶ K),
      a ≫ u = (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι ≫ b →
      ∃ F : Δ[1] ⊗ Δ[n] ⟶ K,
        Δ[1] ◁ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι ≫ F = u ∧ a ≫ F = b)
    {X : SSet.{0}} (Q : X.Subcomplex) (u : Δ[1] ⊗ (Q : SSet.{0}) ⟶ K) (b : X ⟶ K)
    (hc : a ≫ u = Q.ι ≫ b) :
    ∃ F : Δ[1] ⊗ X ⟶ K, Δ[1] ◁ Q.ι ≫ F = u ∧ a ≫ F = b := by
  let ev : (ihom Δ[1]).obj K ⟶ K := a ≫ (ihom.ev Δ[1]).app K
  have hev : ∀ {Y : SSet.{0}} (g : Y ⟶ (ihom Δ[1]).obj K),
      g ≫ ev = a ≫ MonoidalClosed.uncurry g := by
    intro Y g
    rw [MonoidalClosed.uncurry_eq, ← Category.assoc, ha, Category.assoc]
  have hrlp : (MorphismProperty.monomorphisms SSet.{0}).rlp ev := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    constructor
    intro t b' sq
    obtain ⟨F, hF1, hF2⟩ := hP n (MonoidalClosed.uncurry t) b' (by rw [← hev, sq.w])
    exact ⟨⟨{ l := MonoidalClosed.curry F
              fac_left := by
                rw [← MonoidalClosed.curry_natural_left, hF1, MonoidalClosed.curry_uncurry]
              fac_right := by rw [hev, MonoidalClosed.uncurry_curry, hF2] }⟩⟩
  have := hrlp Q.ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (MonoidalClosed.curry u) Q.ι ev b :=
    ⟨by rw [hev, MonoidalClosed.uncurry_curry, hc]⟩
  refine ⟨MonoidalClosed.uncurry sq.lift, ?_, ?_⟩
  · rw [← MonoidalClosed.uncurry_natural_left, sq.fac_left, MonoidalClosed.uncurry_curry]
  · rw [← hev, sq.fac_right]

noncomputable def sw (X Y : SSet.{0}) : X ⊗ Y ⟶ Y ⊗ X :=
  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd _ _)
    (CartesianMonoidalCategory.fst _ _)

lemma sw_sw (X Y : SSet.{0}) : sw X Y ≫ sw Y X = 𝟙 _ := rfl

lemma sw_nat_left {X X' : SSet.{0}} (f : X ⟶ X') (Y : SSet.{0}) :
    f ▷ Y ≫ sw X' Y = sw X Y ≫ Y ◁ f := rfl

lemma ι₁_sw (X : SSet.{0}) : ι₁ ≫ sw X Δ[1] = at1 := rfl

lemma ι₀_sw (X : SSet.{0}) : ι₀ ≫ sw X Δ[1] = at0 := rfl

lemma hep1 (hK : HF K) {X : SSet.{0}} (Q : X.Subcomplex) (h : (Q : SSet.{0}) ⊗ Δ[1] ⟶ K)
    (b : X ⟶ K) (hc : ι₁ ≫ h = Q.ι ≫ b) :
    ∃ G : X ⊗ Δ[1] ⟶ K, Q.ι ▷ Δ[1] ≫ G = h ∧ ι₁ ≫ G = b := by
  obtain ⟨F, hF1, hF2⟩ := hep_left (K := K) at1 (fun _ => rfl) (fun n u b hc => prism hK u b hc)
    Q (sw _ _ ≫ h) b (by rw [← hc]; rfl)
  refine ⟨sw _ _ ≫ F, ?_, ?_⟩
  · rw [← Category.assoc, sw_nat_left, Category.assoc, hF1, ← Category.assoc, sw_sw,
      Category.id_comp]
  · rw [← Category.assoc, ι₁_sw, hF2]

lemma hep0 (hK : HF K) {X : SSet.{0}} (Q : X.Subcomplex) (h : (Q : SSet.{0}) ⊗ Δ[1] ⟶ K)
    (b : X ⟶ K) (hc : ι₀ ≫ h = Q.ι ≫ b) :
    ∃ G : X ⊗ Δ[1] ⟶ K, Q.ι ▷ Δ[1] ≫ G = h ∧ ι₀ ≫ G = b := by
  obtain ⟨F, hF1, hF2⟩ := hep_left (K := K) at0 (fun _ => rfl) (fun n u b hc => prism0 hK u b hc)
    Q (sw _ _ ≫ h) b (by rw [← hc]; rfl)
  refine ⟨sw _ _ ≫ F, ?_, ?_⟩
  · rw [← Category.assoc, sw_nat_left, Category.assoc, hF1, ← Category.assoc, sw_sw,
      Category.id_comp]
  · rw [← Category.assoc, ι₀_sw, hF2]

end HEP

section Htpy

variable {X Y Z : SSet.{0}}

def Htpy (f g : X ⟶ Y) : Prop := ∃ h : X ⊗ Δ[1] ⟶ Y, ι₀ ≫ h = f ∧ ι₁ ≫ h = g

lemma htpy_iff (f g : X ⟶ Y) : Nonempty (SSet.Homotopy f g) ↔ Htpy f g := by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.h, H.h₀, H.h₁⟩
  · rintro ⟨h, h0, h1⟩
    exact ⟨{ h := h, h₀ := h0, h₁ := h1, rel := by
              ext n ⟨⟨x, hx⟩, _⟩
              exact (hx : False).elim }⟩

lemma Htpy.refl (f : X ⟶ Y) : Htpy f f :=
  ⟨CartesianMonoidalCategory.fst _ _ ≫ f, rfl, rfl⟩

lemma Htpy.of_eq {f g : X ⟶ Y} (h : f = g) : Htpy f g := h ▸ Htpy.refl f

lemma Htpy.postcomp {f g : X ⟶ Y} (h : Htpy f g) (k : Y ⟶ Z) : Htpy (f ≫ k) (g ≫ k) := by
  obtain ⟨h, rfl, rfl⟩ := h
  exact ⟨h ≫ k, by rw [Category.assoc], by rw [Category.assoc]⟩

lemma Htpy.precomp {f g : Y ⟶ Z} (h : Htpy f g) (k : X ⟶ Y) : Htpy (k ≫ f) (k ≫ g) := by
  obtain ⟨h, rfl, rfl⟩ := h
  exact ⟨k ▷ _ ≫ h, rfl, rfl⟩

end Htpy
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Square

variable {X K : SSet.{0}}

def bdQ (X : SSet.{0}) : (X ⊗ Δ[1]).Subcomplex :=
  (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).preimage (CartesianMonoidalCategory.snd X Δ[1])

lemma c0_ne_c1 {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ) : (ι₀.app Δ x).2 ≠ (ι₁.app Δ x).2 := by
  induction Δ using Opposite.rec with | _ Δ => ?_
  induction Δ using SimplexCategory.rec with | _ m => ?_
  intro h
  have := congrArg Fin.val (DFunLike.congr_fun h (0 : Fin (m + 1)))
  have h0 : (((ι₀.app (op ⦋m⦌) x).2 (0 : Fin (m + 1)) : Fin 2) : ℕ) = 0 := rfl
  have h1 : (((ι₁.app (op ⦋m⦌) x).2 (0 : Fin (m + 1)) : Fin 2) : ℕ) = 1 := rfl
  omega

lemma bd_cases {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ) (e : (Δ[1] : SSet.{0}).obj Δ)
    (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj Δ) :
    e = (ι₀.app Δ x).2 ∨ e = (ι₁.app Δ x).2 := by
  induction Δ using Opposite.rec with | _ Δ => ?_
  induction Δ using SimplexCategory.rec with | _ m => ?_
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).1 he
  have hv : ∀ t, ((e t : Fin 2) : ℕ) = 1 - j := fun t => by
    have : e t ≠ j := fun h => hj ⟨t, h⟩
    have := (e t).isLt; have := j.isLt
    have : ((e t : Fin 2) : ℕ) ≠ j := fun h => ‹e t ≠ j› (Fin.ext h)
    omega
  rcases (by have := j.isLt; omega : (j : ℕ) = 1 ∨ (j : ℕ) = 0) with h | h
  · exact Or.inl (DFunLike.ext _ _ fun t => Fin.ext (by rw [hv t, h]; rfl))
  · exact Or.inr (DFunLike.ext _ _ fun t => Fin.ext (by rw [hv t, h]; rfl))

lemma c0_mem {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ) :
    (ι₀.app Δ x).2 ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj Δ := by
  induction Δ using Opposite.rec with | _ Δ => ?_
  induction Δ using SimplexCategory.rec with | _ m => ?_
  exact (mem_boundary_iff_notMem_range _).2 ⟨1, fun ⟨t, ht⟩ => by
    have h0 : (((ι₀.app (op ⦋m⦌) x).2 t : Fin 2) : ℕ) = 0 := rfl
    have := congrArg Fin.val ht
    simp only [Fin.val_one] at this
    omega⟩

lemma c1_mem {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ) :
    (ι₁.app Δ x).2 ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj Δ := by
  induction Δ using Opposite.rec with | _ Δ => ?_
  induction Δ using SimplexCategory.rec with | _ m => ?_
  exact (mem_boundary_iff_notMem_range _).2 ⟨0, fun ⟨t, ht⟩ => by
    have h0 : (((ι₁.app (op ⦋m⦌) x).2 t : Fin 2) : ℕ) = 1 := rfl
    have := congrArg Fin.val ht
    simp only [Fin.val_zero] at this
    omega⟩

lemma c0_map {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') (x : X.obj Δ) :
    (Δ[1] : SSet.{0}).map θ (ι₀.app Δ x).2 = (ι₀.app Δ' (X.map θ x)).2 :=
  congrArg Prod.snd (ConcreteCategory.congr_hom (ι₀.naturality θ) x).symm

lemma c1_map {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') (x : X.obj Δ) :
    (Δ[1] : SSet.{0}).map θ (ι₁.app Δ x).2 = (ι₁.app Δ' (X.map θ x)).2 :=
  congrArg Prod.snd (ConcreteCategory.congr_hom (ι₁.naturality θ) x).symm

open Classical in
noncomputable def bdCase {T : SSet.{0}} (l r : X ⊗ T ⟶ K) : (bdQ X : SSet.{0}) ⊗ T ⟶ K where
  app Δ := TypeCat.ofHom (fun p =>
    if p.1.1.2 = (ι₀.app Δ p.1.1.1).2 then l.app Δ ((p.1.1.1, p.2) : (X ⊗ T).obj Δ)
    else r.app Δ ((p.1.1.1, p.2) : (X ⊗ T).obj Δ))
  naturality Δ Δ' θ := by
    ext ⟨⟨⟨x, e⟩, he⟩, s⟩
    change (if (Δ[1] : SSet.{0}).map θ e = (ι₀.app Δ' (X.map θ x)).2 then
        l.app Δ' ((X.map θ x, T.map θ s) : (X ⊗ T).obj Δ')
      else r.app Δ' ((X.map θ x, T.map θ s) : (X ⊗ T).obj Δ')) =
      K.map θ (if e = (ι₀.app Δ x).2 then l.app Δ ((x, s) : (X ⊗ T).obj Δ)
        else r.app Δ ((x, s) : (X ⊗ T).obj Δ))
    rcases bd_cases x e he with h | h
    · have h' : (Δ[1] : SSet.{0}).map θ e = (ι₀.app Δ' (X.map θ x)).2 := by rw [h, c0_map]
      rw [if_pos h', if_pos h]
      exact ConcreteCategory.congr_hom (l.naturality θ) ((x, s) : (X ⊗ T).obj Δ)
    · have h' : (Δ[1] : SSet.{0}).map θ e ≠ (ι₀.app Δ' (X.map θ x)).2 := by
        rw [h, c1_map]; exact (c0_ne_c1 _).symm
      have h'' : e ≠ (ι₀.app Δ x).2 := by rw [h]; exact (c0_ne_c1 _).symm
      rw [if_neg h', if_neg h'']
      exact ConcreteCategory.congr_hom (r.naturality θ) ((x, s) : (X ⊗ T).obj Δ)

lemma bdCase_pos {T : SSet.{0}} (l r : X ⊗ T ⟶ K) {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ)
    (s : T.obj Δ) (hm : (ι₀.app Δ x) ∈ (bdQ X).obj Δ) :
    (bdCase l r).app Δ ((⟨ι₀.app Δ x, hm⟩, s) : ((bdQ X : SSet.{0}) ⊗ T).obj Δ) =
      l.app Δ ((x, s) : (X ⊗ T).obj Δ) :=
  if_pos rfl

lemma bdCase_neg {T : SSet.{0}} (l r : X ⊗ T ⟶ K) {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ)
    (s : T.obj Δ) (hm : (ι₁.app Δ x) ∈ (bdQ X).obj Δ) :
    (bdCase l r).app Δ ((⟨ι₁.app Δ x, hm⟩, s) : ((bdQ X : SSet.{0}) ⊗ T).obj Δ) =
      r.app Δ ((x, s) : (X ⊗ T).obj Δ) :=
  if_neg (c0_ne_c1 x).symm

lemma ι₀_mem_bdQ {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ) : ι₀.app Δ x ∈ (bdQ X).obj Δ := c0_mem x

lemma ι₁_mem_bdQ {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ) : ι₁.app Δ x ∈ (bdQ X).obj Δ := c1_mem x

lemma square (hK : HF K) (l r t : X ⊗ Δ[1] ⟶ K) (h1 : ι₁ ≫ l = ι₀ ≫ t)
    (h2 : ι₁ ≫ r = ι₁ ≫ t) : Htpy (ι₀ ≫ l) (ι₀ ≫ r) := by
  obtain ⟨G, hG1, hG2⟩ := hep1 hK (bdQ X) (bdCase l r) t (by
    ext Δ ⟨⟨x, e⟩, he⟩
    rcases bd_cases x e he with h | h
    · subst h
      refine (bdCase_pos l r x _ _).trans ?_
      have : (ι₁ ≫ l).app Δ x = (ι₀ ≫ t).app Δ x := by rw [h1]
      exact this
    · subst h
      refine (bdCase_neg l r x _ _).trans ?_
      have : (ι₁ ≫ r).app Δ x = (ι₁ ≫ t).app Δ x := by rw [h2]
      exact this)
  refine ⟨ι₀ ≫ G, ?_, ?_⟩
  · ext Δ x
    have h : ((bdQ X).ι ▷ Δ[1] ≫ G).app Δ
        ((⟨ι₀.app Δ x, ι₀_mem_bdQ x⟩, (ι₀.app Δ x).2) : ((bdQ X : SSet.{0}) ⊗ Δ[1]).obj Δ) =
        (bdCase l r).app Δ
        ((⟨ι₀.app Δ x, ι₀_mem_bdQ x⟩, (ι₀.app Δ x).2) : ((bdQ X : SSet.{0}) ⊗ Δ[1]).obj Δ) := by
      rw [hG1]
    exact h.trans (bdCase_pos l r x _ _)
  · ext Δ x
    have h : ((bdQ X).ι ▷ Δ[1] ≫ G).app Δ
        ((⟨ι₁.app Δ x, ι₁_mem_bdQ x⟩, (ι₀.app Δ x).2) : ((bdQ X : SSet.{0}) ⊗ Δ[1]).obj Δ) =
        (bdCase l r).app Δ
        ((⟨ι₁.app Δ x, ι₁_mem_bdQ x⟩, (ι₀.app Δ x).2) : ((bdQ X : SSet.{0}) ⊗ Δ[1]).obj Δ) := by
      rw [hG1]
    exact h.trans (bdCase_neg l r x _ _)

lemma Htpy.symm (hK : HF K) {f g : X ⟶ K} (h : Htpy f g) : Htpy g f := by
  obtain ⟨e, rfl, rfl⟩ := h
  have := square hK (CartesianMonoidalCategory.fst _ _ ≫ ι₁ ≫ e) e
    (CartesianMonoidalCategory.fst _ _ ≫ ι₁ ≫ e) (by rw [ι₁_fst_assoc, ι₀_fst_assoc])
    (by rw [ι₁_fst_assoc])
  rwa [ι₀_fst_assoc] at this

lemma Htpy.trans (hK : HF K) {f g h : X ⟶ K} (h1 : Htpy f g) (h2 : Htpy g h) : Htpy f h := by
  obtain ⟨e1, rfl, rfl⟩ := h1
  obtain ⟨e2, he2, rfl⟩ := h2
  have := square hK e1 (CartesianMonoidalCategory.fst _ _ ≫ ι₁ ≫ e2) e2 he2.symm
    (by rw [ι₁_fst_assoc])
  rwa [ι₀_fst_assoc] at this

end Square
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Hwe

variable {X Y Z : SSet.{0}}

abbrev hwe : MorphismProperty SSet.{0} := SSet.weakEquivalences.{0}

lemma hwe_iff (f : X ⟶ Y) : hwe f ↔ ∀ K : SSet.{0}, KanComplex K →
    (∀ g : X ⟶ K, ∃ h : Y ⟶ K, Htpy (f ≫ h) g) ∧
    ∀ h h' : Y ⟶ K, Htpy (f ≫ h) (f ≫ h') → Htpy h h' :=
  forall_congr' fun _ => forall_congr' fun _ => and_congr
    (forall_congr' fun _ => exists_congr fun _ => htpy_iff _ _)
    (forall_congr' fun _ => forall_congr' fun _ => imp_congr (htpy_iff _ _) (htpy_iff _ _))

lemma hwe_of_he (f : X ⟶ Y) (g : Y ⟶ X) (h1 : Htpy (f ≫ g) (𝟙 X) ∨ Htpy (𝟙 X) (f ≫ g))
    (h2 : Htpy (g ≫ f) (𝟙 Y) ∨ Htpy (𝟙 Y) (g ≫ f)) : hwe f := by
  rw [hwe_iff]
  intro K hK
  have hF : HF K := hornFill
  constructor
  · intro u
    refine ⟨g ≫ u, ?_⟩
    rcases h1 with h1 | h1
    · simpa using h1.postcomp u
    · simpa using (h1.postcomp u).symm hF
  · intro h h' hh
    have a : Htpy (g ≫ f ≫ h) (g ≫ f ≫ h') := hh.precomp g
    have b : ∀ k : Y ⟶ K, Htpy k (g ≫ f ≫ k) := fun k => by
      rcases h2 with h2 | h2
      · simpa using (h2.postcomp k).symm hF
      · simpa using h2.postcomp k
    exact ((b h).trans hF a).trans hF ((b h').symm hF)

lemma hwe_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : hwe f) (hg : hwe g) : hwe (f ≫ g) := by
  rw [hwe_iff] at hf hg ⊢
  intro K hK
  have hF : HF K := hornFill
  refine ⟨fun u => ?_, fun h h' hh => ?_⟩
  · obtain ⟨v, hv⟩ := (hf K hK).1 u
    obtain ⟨w, hw⟩ := (hg K hK).1 v
    exact ⟨w, by simpa using (hw.precomp f).trans hF hv⟩
  · exact (hg K hK).2 _ _ ((hf K hK).2 _ _ (by simpa using hh))

lemma hwe_of_comp_left {f : X ⟶ Y} {g : Y ⟶ Z} (hf : hwe f) (hfg : hwe (f ≫ g)) : hwe g := by
  rw [hwe_iff] at hf hfg ⊢
  intro K hK
  refine ⟨fun u => ?_, fun h h' hh => ?_⟩
  · obtain ⟨w, hw⟩ := (hfg K hK).1 (f ≫ u)
    exact ⟨w, (hf K hK).2 _ _ (by simpa using hw)⟩
  · exact (hfg K hK).2 _ _ (by simpa using hh.precomp f)

lemma hwe_of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z} (hg : hwe g) (hfg : hwe (f ≫ g)) : hwe f := by
  rw [hwe_iff] at hg hfg ⊢
  intro K hK
  have hF : HF K := hornFill
  refine ⟨fun u => ?_, fun h h' hh => ?_⟩
  · obtain ⟨w, hw⟩ := (hfg K hK).1 u
    exact ⟨g ≫ w, by simpa using hw⟩
  · obtain ⟨w, hw⟩ := (hg K hK).1 h
    obtain ⟨w', hw'⟩ := (hg K hK).1 h'
    have a : Htpy ((f ≫ g) ≫ w) ((f ≫ g) ≫ w') := by
      have := ((hw.precomp f).trans hF hh).trans hF ((hw'.precomp f).symm hF)
      simpa using this
    have b := ((hfg K hK).2 _ _ a).precomp g
    exact ((hw.symm hF).trans hF b).trans hF hw'

lemma hwe_of_rlp (q : X ⟶ Y) (hq : modelCategoryQuillen.I.rlp q) : hwe q := by
  rw [← rlp_monomorphisms] at hq
  have := hq (⊥ : Y.Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to X) (⊥ : Y.Subcomplex).ι q (𝟙 Y) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let σ : Y ⟶ X := sq.lift
  have hσ : σ ≫ q = 𝟙 Y := sq.fac_right
  let top : (bdQ X : SSet.{0}) ⟶ X := (ρ_ _).inv ≫ bdCase (T := 𝟙_ SSet.{0})
    (CartesianMonoidalCategory.fst _ _) (CartesianMonoidalCategory.fst _ _ ≫ q ≫ σ)
  have := hq (bdQ X).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq2 : CommSq top (bdQ X).ι q (CartesianMonoidalCategory.fst _ _ ≫ q) := ⟨by
    ext Δ ⟨⟨x, e⟩, he⟩
    rcases bd_cases x e he with h | h
    · subst h
      exact congrArg (q.app Δ) (bdCase_pos _ _ x _ _)
    · subst h
      refine (congrArg (q.app Δ) (bdCase_neg _ _ x _ _)).trans ?_
      change (q ≫ σ ≫ q).app Δ x = q.app Δ x
      rw [hσ, Category.comp_id]⟩
  refine hwe_of_he q σ (Or.inr ⟨sq2.lift, ?_, ?_⟩) (Or.inl (Htpy.of_eq hσ))
  · ext Δ x
    have h : ((bdQ X).ι ≫ sq2.lift).app Δ ⟨ι₀.app Δ x, ι₀_mem_bdQ x⟩ =
        top.app Δ ⟨ι₀.app Δ x, ι₀_mem_bdQ x⟩ := by rw [sq2.fac_left]
    exact h.trans (bdCase_pos _ _ x _ _)
  · ext Δ x
    have h : ((bdQ X).ι ≫ sq2.lift).app Δ ⟨ι₁.app Δ x, ι₁_mem_bdQ x⟩ =
        top.app Δ ⟨ι₁.app Δ x, ι₁_mem_bdQ x⟩ := by rw [sq2.fac_left]
    exact h.trans (bdCase_neg _ _ x _ _)

end Hwe
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section DR

variable {X Y C K : SSet.{0}}

lemma app_congr {X Y : SSet.{0}} {f g : X ⟶ Y} (h : f = g) (Δ : SimplexCategoryᵒᵖ)
    (x : X.obj Δ) : f.app Δ x = g.app Δ x := by rw [h]

def IsDR (Q : X.Subcomplex) : Prop :=
  ∃ H : X ⊗ Δ[1] ⟶ X,
    ((ι₀ ≫ H = 𝟙 X ∧ Subcomplex.range (ι₁ ≫ H) ≤ Q) ∨
      (ι₁ ≫ H = 𝟙 X ∧ Subcomplex.range (ι₀ ≫ H) ≤ Q)) ∧
    ∀ (Δ : SimplexCategoryᵒᵖ) (p : (X ⊗ Δ[1]).obj Δ), p.1 ∈ Q.obj Δ → H.app Δ p ∈ Q.obj Δ

noncomputable def drRestr (Q : X.Subcomplex) (H : X ⊗ Δ[1] ⟶ X)
    (hp : ∀ (Δ : SimplexCategoryᵒᵖ) (p : (X ⊗ Δ[1]).obj Δ), p.1 ∈ Q.obj Δ → H.app Δ p ∈ Q.obj Δ) :
    (Q : SSet.{0}) ⊗ Δ[1] ⟶ (Q : SSet.{0}) :=
  Subcomplex.lift (Q.ι ▷ Δ[1] ≫ H) (by
    rintro Δ _ ⟨p, rfl⟩
    exact hp Δ _ p.1.2)

lemma drRestr_ι (Q : X.Subcomplex) (H : X ⊗ Δ[1] ⟶ X) (hp) :
    drRestr Q H hp ≫ Q.ι = Q.ι ▷ Δ[1] ≫ H := rfl

lemma IsDR.data {Q : X.Subcomplex} (h : IsDR Q) :
    ∃ (ρ : X ⟶ (Q : SSet.{0})) (HQ : (Q : SSet.{0}) ⊗ Δ[1] ⟶ (Q : SSet.{0})),
      ((Htpy (𝟙 X) (ρ ≫ Q.ι) ∧ ι₀ ≫ HQ = 𝟙 _ ∧ ι₁ ≫ HQ = Q.ι ≫ ρ) ∨
       (Htpy (ρ ≫ Q.ι) (𝟙 X) ∧ ι₁ ≫ HQ = 𝟙 _ ∧ ι₀ ≫ HQ = Q.ι ≫ ρ)) := by
  obtain ⟨H, hH, hp⟩ := h
  rcases hH with ⟨h0, hr⟩ | ⟨h1, hr⟩
  · refine ⟨Subcomplex.lift (ι₁ ≫ H) hr, drRestr Q H hp, Or.inl ⟨⟨H, h0, rfl⟩, ?_, ?_⟩⟩
    · rw [← cancel_mono Q.ι, Category.assoc, drRestr_ι, ι₀_comp_assoc, h0, Category.comp_id,
        Category.id_comp]
    · rw [← cancel_mono Q.ι, Category.assoc, drRestr_ι, ι₁_comp_assoc, Category.assoc,
        Subcomplex.lift_ι]
  · refine ⟨Subcomplex.lift (ι₀ ≫ H) hr, drRestr Q H hp, Or.inr ⟨⟨H, rfl, h1⟩, ?_, ?_⟩⟩
    · rw [← cancel_mono Q.ι, Category.assoc, drRestr_ι, ι₁_comp_assoc, h1, Category.comp_id,
        Category.id_comp]
    · rw [← cancel_mono Q.ι, Category.assoc, drRestr_ι, ι₀_comp_assoc, Category.assoc,
        Subcomplex.lift_ι]

lemma IsDR.hwe {Q : X.Subcomplex} (h : IsDR Q) : hwe Q.ι := by
  obtain ⟨ρ, HQ, h | h⟩ := h.data
  · exact hwe_of_he Q.ι ρ (Or.inr ⟨HQ, h.2.1, h.2.2⟩) (Or.inr h.1)
  · exact hwe_of_he Q.ι ρ (Or.inl ⟨HQ, h.2.2, h.2.1⟩) (Or.inl h.1)

lemma IsDR.ext {Q : X.Subcomplex} (h : IsDR Q) (hK : HF K) (a : (Q : SSet.{0}) ⟶ K) :
    ∃ l : X ⟶ K, Q.ι ≫ l = a := by
  obtain ⟨ρ, HQ, h | h⟩ := h.data
  · obtain ⟨G, hG1, -⟩ := hep1 hK Q (HQ ≫ a) (ρ ≫ a) (by rw [← Category.assoc, h.2.2,
      Category.assoc])
    exact ⟨ι₀ ≫ G, by rw [← ι₀_comp_assoc, hG1, ← Category.assoc, h.2.1, Category.id_comp]⟩
  · obtain ⟨G, hG1, -⟩ := hep0 hK Q (HQ ≫ a) (ρ ≫ a) (by rw [← Category.assoc, h.2.2,
      Category.assoc])
    exact ⟨ι₁ ≫ G, by rw [← ι₁_comp_assoc, hG1, ← Category.assoc, h.2.1, Category.id_comp]⟩

lemma IsDR.unionProd_right {Q : X.Subcomplex} (h : IsDR Q) (A : C.Subcomplex) :
    IsDR (A.unionProd Q) := by
  obtain ⟨H, hH, hp⟩ := h
  refine ⟨(α_ C X Δ[1]).hom ≫ C ◁ H, ?_, ?_⟩
  · rcases hH with ⟨h0, hr⟩ | ⟨h1, hr⟩
    · refine Or.inl ⟨?_, ?_⟩
      · ext Δ ⟨c, x⟩
        · rfl
        · exact app_congr h0 Δ x
      · rintro Δ _ ⟨⟨c, x⟩, rfl⟩
        exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hr Δ ⟨x, rfl⟩))
    · refine Or.inr ⟨?_, ?_⟩
      · ext Δ ⟨c, x⟩
        · rfl
        · exact app_congr h1 Δ x
      · rintro Δ _ ⟨⟨c, x⟩, rfl⟩
        exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hr Δ ⟨x, rfl⟩))
  · rintro Δ ⟨⟨c, x⟩, t⟩ hm
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hm with hm | hm
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hp Δ (x, t) hm))
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hm)

lemma IsDR.unionProd_left {Q : X.Subcomplex} (h : IsDR Q) (B : Y.Subcomplex) :
    IsDR (Q.unionProd B) := by
  obtain ⟨H, hH, hp⟩ := h
  refine ⟨CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _)
    (CartesianMonoidalCategory.snd _ _) ≫ H)
    (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _), ?_, ?_⟩
  · rcases hH with ⟨h0, hr⟩ | ⟨h1, hr⟩
    · refine Or.inl ⟨?_, ?_⟩
      · ext Δ ⟨x, y⟩
        · exact app_congr h0 Δ x
        · rfl
      · rintro Δ _ ⟨⟨x, y⟩, rfl⟩
        exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (hr Δ ⟨x, rfl⟩))
    · refine Or.inr ⟨?_, ?_⟩
      · ext Δ ⟨x, y⟩
        · exact app_congr h1 Δ x
        · rfl
      · rintro Δ _ ⟨⟨x, y⟩, rfl⟩
        exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (hr Δ ⟨x, rfl⟩))
  · rintro Δ ⟨⟨x, y⟩, t⟩ hm
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hm with hm | hm
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hm)
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (hp Δ (x, t) hm))

end DR
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Mix

variable {n : ℕ}

noncomputable def mixMap (f₀ f₁ : Fin (n + 1) →o Fin (n + 1)) (h : ∀ v, f₀ v ≤ f₁ v) :
    (Δ[n] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[n] where
  app Δ := TypeCat.ofHom fun p => stdSimplex.objMk
    { toFun := fun i => if stdSimplex.asOrderHom p.2 i = 0 then f₀ (stdSimplex.asOrderHom p.1 i)
        else f₁ (stdSimplex.asOrderHom p.1 i)
      monotone' := fun i i' hi => by
        have ha := (stdSimplex.asOrderHom p.1).monotone hi
        have ht := (stdSimplex.asOrderHom p.2).monotone hi
        by_cases h0 : stdSimplex.asOrderHom p.2 i = 0
        · by_cases h0' : stdSimplex.asOrderHom p.2 i' = 0
          · simpa only [if_pos h0, if_pos h0'] using f₀.monotone ha
          · simpa only [if_pos h0, if_neg h0'] using (h _).trans (f₁.monotone ha)
        · have h0' : stdSimplex.asOrderHom p.2 i' ≠ 0 := fun h' => h0 (by
            rw [h'] at ht; exact le_antisymm ht (Fin.zero_le _))
          simpa only [if_neg h0, if_neg h0'] using f₁.monotone ha }
  naturality Δ Δ' θ := by
    ext p
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ m => ?_
    induction Δ' using Opposite.rec with | _ Δ' => ?_
    induction Δ' using SimplexCategory.rec with | _ m' => ?_
    exact DFunLike.ext _ _ fun i => rfl

lemma mixMap_apply (f₀ f₁ : Fin (n + 1) →o Fin (n + 1)) (h : ∀ v, f₀ v ≤ f₁ v) {m : ℕ}
    (a : (Δ[n] : SSet.{0}) _⦋m⦌) (t : (Δ[1] : SSet.{0}) _⦋m⦌) (i : Fin (m + 1)) :
    (mixMap f₀ f₁ h).app (op ⦋m⦌) (a, t) i = if t i = 0 then f₀ (a i) else f₁ (a i) := rfl

lemma mixMap_ι₀ (f₁ : Fin (n + 1) →o Fin (n + 1)) (h : ∀ v, (OrderHom.id : _ →o _) v ≤ f₁ v) :
    ι₀ ≫ mixMap OrderHom.id f₁ h = 𝟙 _ := by
  ext Δ a
  induction Δ using Opposite.rec with | _ Δ => ?_
  induction Δ using SimplexCategory.rec with | _ m => ?_
  exact DFunLike.ext _ _ fun i => rfl

lemma mixMap_ι₁ (f₀ : Fin (n + 1) →o Fin (n + 1)) (h : ∀ v, f₀ v ≤ (OrderHom.id : _ →o _) v) :
    ι₁ ≫ mixMap f₀ OrderHom.id h = 𝟙 _ := by
  ext Δ a
  induction Δ using Opposite.rec with | _ Δ => ?_
  induction Δ using SimplexCategory.rec with | _ m => ?_
  exact DFunLike.ext _ _ fun i => rfl

abbrev vtx (ε : Fin 2) : (Δ[1] : SSet.{0}).Subcomplex := stdSimplex.face {ε}

lemma vtx1_isDR : IsDR (vtx 1) := by
  refine ⟨mixMap OrderHom.id ⟨fun _ => 1, fun _ _ _ => le_rfl⟩ (fun v => Fin.le_last v),
    Or.inl ⟨mixMap_ι₀ _ _, ?_⟩, ?_⟩
  · rintro Δ _ ⟨a, rfl⟩
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ m => ?_
    exact (stdSimplex.mem_face_iff _ _).2 fun i => by simp; rfl
  · rintro Δ ⟨a, t⟩ ha
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ m => ?_
    rw [stdSimplex.mem_face_iff] at ha ⊢
    intro i
    have := ha i
    simp only [Finset.mem_singleton] at this ⊢
    show (if t i = 0 then a i else 1) = 1
    split_ifs
    · exact this
    · rfl

lemma vtx0_isDR : IsDR (vtx 0) := by
  refine ⟨mixMap ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ OrderHom.id (fun v => Fin.zero_le v),
    Or.inr ⟨mixMap_ι₁ _ _, ?_⟩, ?_⟩
  · rintro Δ _ ⟨a, rfl⟩
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ m => ?_
    exact (stdSimplex.mem_face_iff _ _).2 fun i => by simp; rfl
  · rintro Δ ⟨a, t⟩ ha
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ m => ?_
    rw [stdSimplex.mem_face_iff] at ha ⊢
    intro i
    have := ha i
    simp only [Finset.mem_singleton] at this ⊢
    show (if t i = 0 then 0 else a i) = 0
    split_ifs
    · rfl
    · exact this

lemma horn_isDR (k : Fin (n + 2)) : IsDR (horn.{0} (n + 1) k) := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨mixMap ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ OrderHom.id (fun v => Fin.zero_le v),
      Or.inr ⟨mixMap_ι₁ _ _, ?_⟩, ?_⟩
    · rintro Δ _ ⟨a, rfl⟩
      induction Δ using Opposite.rec with | _ Δ => ?_
      induction Δ using SimplexCategory.rec with | _ m => ?_
      refine (mem_horn_iff_notMem_range _ _).2 ⟨1, by simp, fun ⟨i, hi⟩ => ?_⟩
      have h0 : ((ι₀ ≫ mixMap (n := n + 1) ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ OrderHom.id
        (fun v => Fin.zero_le v)).app (op ⦋m⦌) a) i = 0 := rfl
      rw [h0] at hi
      exact absurd hi (by simp)
    · rintro Δ ⟨a, t⟩ ha
      induction Δ using Opposite.rec with | _ Δ => ?_
      induction Δ using SimplexCategory.rec with | _ m => ?_
      rw [mem_horn_iff_notMem_range] at ha ⊢
      obtain ⟨j, hj, hja⟩ := ha
      refine ⟨j, hj, fun ⟨i, hi⟩ => ?_⟩
      replace hi : (if t i = 0 then 0 else a i) = j := hi
      split_ifs at hi
      · exact hj hi.symm
      · exact hja ⟨i, hi⟩
  · refine ⟨mixMap OrderHom.id ⟨fun v => max v k, fun _ _ h => max_le_max_right k h⟩
      (fun v => le_max_left v k), Or.inl ⟨mixMap_ι₀ _ _, ?_⟩, ?_⟩
    · rintro Δ _ ⟨a, rfl⟩
      induction Δ using Opposite.rec with | _ Δ => ?_
      induction Δ using SimplexCategory.rec with | _ m => ?_
      refine (mem_horn_iff_notMem_range _ _).2 ⟨0, fun h => hk h.symm, fun ⟨i, hi⟩ => ?_⟩
      have h1 : ((ι₁ ≫ mixMap (n := n + 1) OrderHom.id ⟨fun v => max v k,
        fun _ _ h => max_le_max_right k h⟩ (fun v => le_max_left v k)).app (op ⦋m⦌) a) i =
        max (a i) k := rfl
      rw [h1] at hi
      exact hk (le_antisymm (hi ▸ le_max_right _ _) (Fin.zero_le _))
    · rintro Δ ⟨a, t⟩ ha
      induction Δ using Opposite.rec with | _ Δ => ?_
      induction Δ using SimplexCategory.rec with | _ m => ?_
      rw [mem_horn_iff_notMem_range] at ha ⊢
      obtain ⟨j, hj, hja⟩ := ha
      refine ⟨j, hj, fun ⟨i, hi⟩ => ?_⟩
      replace hi : (if t i = 0 then a i else max (a i) k) = j := hi
      split_ifs at hi
      · exact hja ⟨i, hi⟩
      · rcases max_choice (a i) k with h | h
        · exact hja ⟨i, by rw [← hi]; exact h.symm⟩
        · exact hj (by rw [← hi]; exact h)

end Mix
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section SDR

variable {X K : SSet.{0}}

open Classical in
noncomputable def bdCaseA {T : SSet.{0}} (A : X.Subcomplex) (l r : X ⊗ T ⟶ K)
    (hlr : ∀ (Δ : SimplexCategoryᵒᵖ) (x : X.obj Δ) (s : T.obj Δ), x ∈ A.obj Δ →
      l.app Δ ((x, s) : (X ⊗ T).obj Δ) = r.app Δ ((x, s) : (X ⊗ T).obj Δ)) :
    (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex) : SSet.{0}) ⊗ T ⟶ K where
  app Δ := TypeCat.ofHom (fun p =>
    if p.1.1.2 = (ι₀.app Δ p.1.1.1).2 then l.app Δ ((p.1.1.1, p.2) : (X ⊗ T).obj Δ)
    else r.app Δ ((p.1.1.1, p.2) : (X ⊗ T).obj Δ))
  naturality Δ Δ' θ := by
    ext ⟨⟨⟨x, e⟩, he⟩, s⟩
    change (if (Δ[1] : SSet.{0}).map θ e = (ι₀.app Δ' (X.map θ x)).2 then
        l.app Δ' ((X.map θ x, T.map θ s) : (X ⊗ T).obj Δ')
      else r.app Δ' ((X.map θ x, T.map θ s) : (X ⊗ T).obj Δ')) =
      K.map θ (if e = (ι₀.app Δ x).2 then l.app Δ ((x, s) : (X ⊗ T).obj Δ)
        else r.app Δ ((x, s) : (X ⊗ T).obj Δ))
    have nl := ConcreteCategory.congr_hom (l.naturality θ) ((x, s) : (X ⊗ T).obj Δ)
    have nr := ConcreteCategory.congr_hom (r.naturality θ) ((x, s) : (X ⊗ T).obj Δ)
    by_cases h : e = (ι₀.app Δ x).2
    · have h' : (Δ[1] : SSet.{0}).map θ e = (ι₀.app Δ' (X.map θ x)).2 := by rw [h, c0_map]
      rw [if_pos h', if_pos h]; exact nl
    · rw [if_neg h]
      by_cases h' : (Δ[1] : SSet.{0}).map θ e = (ι₀.app Δ' (X.map θ x)).2
      · rw [if_pos h']
        rcases (Subcomplex.mem_unionProd_iff _ _ _).1 he with he | he
        · rcases bd_cases x e he with h1 | h1
          · exact (h h1).elim
          · rw [h1, c1_map] at h'; exact ((c0_ne_c1 _) h'.symm).elim
        · exact (hlr Δ' _ _ (A.map θ he)).trans nr
      · rw [if_neg h']; exact nr

lemma sdr_of_hwe (A : X.Subcomplex) [KanComplex X] [KanComplex (A : SSet.{0})] (hA : hwe A.ι) :
    ∃ H : X ⊗ Δ[1] ⟶ X, ι₀ ≫ H = 𝟙 X ∧ Subcomplex.range (ι₁ ≫ H) ≤ A ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (p : (X ⊗ Δ[1]).obj Δ), p.1 ∈ A.obj Δ → H.app Δ p ∈ A.obj Δ := by
  have hFA : HF (A : SSet.{0}) := hornFill
  have hFX : HF X := hornFill
  rw [hwe_iff] at hA
  obtain ⟨r₀, hr₀⟩ := (hA _ inferInstance).1 (𝟙 _)
  obtain ⟨H₁, h10, h11⟩ := hr₀.symm hFA
  obtain ⟨G, hG1, -⟩ := hep1 hFA A H₁ r₀ h11
  let r : X ⟶ (A : SSet.{0}) := ι₀ ≫ G
  have hr : A.ι ≫ r = 𝟙 _ := by
    change A.ι ≫ ι₀ ≫ G = _
    rw [← ι₀_comp_assoc, hG1, h10]
  obtain ⟨G₂, h20, h21⟩ := (hA X inferInstance).2 (𝟙 X) (r ≫ A.ι) (Htpy.of_eq (by
    rw [Category.comp_id, ← Category.assoc, hr, Category.id_comp]))
  have hri : ∀ (Δ : SimplexCategoryᵒᵖ) (x : X.obj Δ), x ∈ A.obj Δ → (r ≫ A.ι).app Δ x = x :=
    fun Δ x hx => congrArg Subtype.val (app_congr hr Δ ⟨x, hx⟩)
  let Q' := A.unionProd (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex)
  let h := bdCaseA A G₂ ((r ≫ A.ι) ▷ Δ[1] ≫ G₂) (fun Δ x s hx => by
    change G₂.app Δ _ = G₂.app Δ (((r ≫ A.ι).app Δ x, s) : (X ⊗ Δ[1]).obj Δ)
    rw [hri Δ x hx])
  obtain ⟨Θ, hΘ1, hΘ2⟩ := hep1 hFX Q' h (CartesianMonoidalCategory.fst _ _ ≫ r ≫ A.ι) (by
    ext Δ ⟨⟨x, e⟩, he⟩
    change (if e = (ι₀.app Δ x).2 then G₂.app Δ (ι₁.app Δ x)
      else G₂.app Δ (ι₁.app Δ ((r ≫ A.ι).app Δ x))) = (r ≫ A.ι).app Δ x
    have e1 : G₂.app Δ (ι₁.app Δ x) = (r ≫ A.ι).app Δ x := app_congr h21 Δ x
    have e2 : G₂.app Δ (ι₁.app Δ ((r ≫ A.ι).app Δ x)) = (r ≫ A.ι).app Δ x :=
      (app_congr h21 Δ _).trans (hri Δ _ (Subtype.coe_prop _))
    split_ifs
    · exact e1
    · exact e2)
  have hΘ : ∀ (Δ : SimplexCategoryᵒᵖ) (x : X.obj Δ) (e : (Δ[1] : SSet.{0}).obj Δ)
      (he : ((x, e) : (X ⊗ Δ[1]).obj Δ) ∈ Q'.obj Δ) (s : (Δ[1] : SSet.{0}).obj Δ),
      Θ.app Δ ((((x, e) : (X ⊗ Δ[1]).obj Δ), s) : ((X ⊗ Δ[1]) ⊗ Δ[1]).obj Δ) =
        h.app Δ ((⟨(x, e), he⟩, s) : ((Q' : SSet.{0}) ⊗ Δ[1]).obj Δ) := fun Δ x e he s => by
    have := app_congr hΘ1 Δ ((⟨(x, e), he⟩, s) : ((Q' : SSet.{0}) ⊗ Δ[1]).obj Δ)
    exact this
  refine ⟨ι₀ ≫ Θ, ?_, ?_, ?_⟩
  · ext Δ x
    refine (hΘ Δ x _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (c0_mem x))) _).trans ?_
    exact (if_pos rfl).trans (app_congr h20 Δ x)
  · rintro Δ _ ⟨x, rfl⟩
    have := (hΘ Δ x _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (c1_mem x)))
      (ι₀.app Δ x).2).trans ((if_neg (c0_ne_c1 x).symm).trans
        (app_congr h20 Δ ((r ≫ A.ι).app Δ x)))
    have key : (ι₁ ≫ ι₀ ≫ Θ).app Δ x = (r ≫ A.ι).app Δ x := this
    exact key ▸ Subtype.coe_prop _
  · rintro Δ ⟨x, e⟩ hx
    have h0 := hΘ Δ x e ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx)) (ι₀.app Δ x).2
    have key : (ι₀ ≫ Θ).app Δ ((x, e) : (X ⊗ Δ[1]).obj Δ) =
        (if e = (ι₀.app Δ x).2 then G₂.app Δ (ι₀.app Δ x)
          else G₂.app Δ (ι₀.app Δ ((r ≫ A.ι).app Δ x))) := h0
    have e1 : G₂.app Δ (ι₀.app Δ x) = x := app_congr h20 Δ x
    have e2 : G₂.app Δ (ι₀.app Δ ((r ≫ A.ι).app Δ x)) = (r ≫ A.ι).app Δ x :=
      app_congr h20 Δ _
    rw [e1, e2] at key
    refine key ▸ ?_
    split_ifs
    · exact hx
    · exact Subtype.coe_prop _

end SDR
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section LemF

variable {X E B : SSet.{0}}

lemma whisker_vtx1 (X : SSet.{0}) :
    X ◁ (vtx 1).ι = CartesianMonoidalCategory.fst X ((vtx 1 : (Δ[1] : SSet.{0}).Subcomplex) :
      SSet.{0}) ≫ ι₁ := by
  ext Δ ⟨x, ⟨e, he⟩⟩
  · rfl
  · induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ m => ?_
    exact DFunLike.ext _ _ fun i => by
      have := (stdSimplex.mem_face_iff _ _).1 he i
      simp only [Finset.mem_singleton] at this
      exact this

lemma whisker_vtx0 (X : SSet.{0}) :
    X ◁ (vtx 0).ι = CartesianMonoidalCategory.fst X ((vtx 0 : (Δ[1] : SSet.{0}).Subcomplex) :
      SSet.{0}) ≫ ι₀ := by
  ext Δ ⟨x, ⟨e, he⟩⟩
  · rfl
  · induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ m => ?_
    exact DFunLike.ext _ _ fun i => by
      have := (stdSimplex.mem_face_iff _ _).1 he i
      simp only [Finset.mem_singleton] at this
      exact this

noncomputable def toVtx (X : SSet.{0}) (ε : Fin 2) (j : X ⟶ X ⊗ Δ[1])
    (hj : Subcomplex.range (j ≫ CartesianMonoidalCategory.snd _ _) ≤ vtx ε) :
    X ⟶ X ⊗ ((vtx ε : (Δ[1] : SSet.{0}).Subcomplex) : SSet.{0}) :=
  CartesianMonoidalCategory.lift (𝟙 X) (Subcomplex.lift (j ≫ CartesianMonoidalCategory.snd _ _) hj)

lemma relHEP (q : E ⟶ B) (ε : Fin 2) (j : ∀ {X : SSet.{0}}, X ⟶ X ⊗ Δ[1])
    (hj : ∀ X : SSet.{0}, Subcomplex.range (j (X := X) ≫ CartesianMonoidalCategory.snd _ _) ≤ vtx ε)
    (hw : ∀ X : SSet.{0}, X ◁ (vtx ε).ι = CartesianMonoidalCategory.fst X _ ≫ j)
    (hL : ∀ (X : SSet.{0}) (Q : X.Subcomplex), HasLiftingProperty (Q.unionProd (vtx ε)).ι q)
    (Q : X.Subcomplex) (h : (Q : SSet.{0}) ⊗ Δ[1] ⟶ E) (b : X ⟶ E) (β : X ⊗ Δ[1] ⟶ B)
    (h1 : j ≫ h = Q.ι ≫ b) (h2 : Q.ι ▷ Δ[1] ≫ β = h ≫ q) (h3 : j ≫ β = b ≫ q) :
    ∃ G : X ⊗ Δ[1] ⟶ E, Q.ι ▷ Δ[1] ≫ G = h ∧ j ≫ G = b ∧ G ≫ q = β := by
  have po := Subcomplex.unionProd.isPushout Q (vtx ε)
  let top := po.desc (CartesianMonoidalCategory.fst _ _ ≫ b) h (by
    rw [hw, Category.assoc, h1, ← Category.assoc, ← Category.assoc]; rfl)
  have := hL X Q
  have sq : CommSq top (Q.unionProd (vtx ε)).ι q β := ⟨by
    apply po.hom_ext
    · rw [po.inl_desc_assoc, Subcomplex.unionProd.ι₁_ι_assoc, hw]
      simp only [Category.assoc]
      rw [h3]
    · rw [po.inr_desc_assoc, Subcomplex.unionProd.ι₂_ι_assoc, h2]⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, sq.fac_left, po.inr_desc]
  · have e : j = toVtx X ε j (hj X) ≫ Subcomplex.unionProd.ι₁ Q (vtx ε) ≫
        (Q.unionProd (vtx ε)).ι := by
      rw [Subcomplex.unionProd.ι₁_ι, hw, ← Category.assoc]
      change j = 𝟙 X ≫ j
      rw [Category.id_comp]
    rw [e, Category.assoc, Category.assoc, sq.fac_left, po.inl_desc, ← Category.assoc]
    change 𝟙 X ≫ b = b
    rw [Category.id_comp]

lemma range_ι₁_snd (X : SSet.{0}) :
    Subcomplex.range (ι₁ (X := X) ≫ CartesianMonoidalCategory.snd _ _) ≤ vtx 1 := by
  rintro Δ _ ⟨x, rfl⟩
  induction Δ using Opposite.rec with | _ Δ => ?_
  induction Δ using SimplexCategory.rec with | _ m => ?_
  exact (stdSimplex.mem_face_iff _ _).2 fun i => Finset.mem_singleton.2 rfl

lemma range_ι₀_snd (X : SSet.{0}) :
    Subcomplex.range (ι₀ (X := X) ≫ CartesianMonoidalCategory.snd _ _) ≤ vtx 0 := by
  rintro Δ _ ⟨x, rfl⟩
  induction Δ using Opposite.rec with | _ Δ => ?_
  induction Δ using SimplexCategory.rec with | _ m => ?_
  exact (stdSimplex.mem_face_iff _ _).2 fun i => Finset.mem_singleton.2 rfl

lemma bot_tensor_ext {T Y : SSet.{0}} (f g : ((⊥ : X.Subcomplex) : SSet.{0}) ⊗ T ⟶ Y) : f = g := by
  ext Δ ⟨⟨x, hx⟩, _⟩
  exact (hx : False).elim

theorem triv_of_hwe_fib (q : E ⟶ B) [KanComplex E] [KanComplex B] (hq : hwe q)
    (hL : ∀ (X : SSet.{0}) (Q : X.Subcomplex) (ε : Fin 2),
      HasLiftingProperty (Q.unionProd (vtx ε)).ι q) :
    modelCategoryQuillen.I.rlp q := by
  have hFE : HF E := hornFill
  have hFB : HF B := hornFill
  have rel1 := fun {X : SSet.{0}} => relHEP (X := X) q 1 ι₁ range_ι₁_snd whisker_vtx1
    (fun X Q => hL X Q 1)
  have rel0 := fun {X : SSet.{0}} => relHEP (X := X) q 0 ι₀ range_ι₀_snd whisker_vtx0
    (fun X Q => hL X Q 0)
  rw [hwe_iff] at hq
  obtain ⟨g, hg1⟩ := (hq E inferInstance).1 (𝟙 E)
  obtain ⟨k, hk0, hk1⟩ := (hq B inferInstance).2 (g ≫ q) (𝟙 B) (by
    simpa using hg1.postcomp q)
  obtain ⟨Kt, -, hKt0, hKtq⟩ := rel0 (⊥ : B.Subcomplex)
    (CartesianMonoidalCategory.fst _ _ ≫ Subcomplex.isInitialBot.to E) g k
    (Subcomplex.isInitialBot.hom_ext _ _) (bot_tensor_ext _ _) hk0
  let s : B ⟶ E := ι₁ ≫ Kt
  have hs : s ≫ q = 𝟙 B := by
    change (ι₁ ≫ Kt) ≫ q = _
    rw [Category.assoc, hKtq, hk1]
  have hgs : Htpy g s := ⟨Kt, hKt0, rfl⟩
  obtain ⟨h, hh0, hh1⟩ := (hg1.symm hFE).trans hFE (hgs.precomp q)
  have hqsq : q ≫ s ≫ q = q := by rw [hs, Category.comp_id]
  obtain ⟨Θ, hΘ1, hΘ2, hΘ3⟩ := rel1 (bdQ E) (bdCase h (h ≫ q ≫ s))
    (CartesianMonoidalCategory.fst _ _ ≫ q ≫ s)
    (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _ ≫
      CartesianMonoidalCategory.fst _ _) (CartesianMonoidalCategory.snd _ _) ≫ h ≫ q)
    (by
      ext Δ ⟨⟨x, e⟩, he⟩
      rcases bd_cases x e he with h' | h'
      · subst h'
        exact (bdCase_pos _ _ x _ _).trans (app_congr hh1 Δ x)
      · subst h'
        refine (bdCase_neg _ _ x _ _).trans ?_
        change (s.app Δ (q.app Δ (h.app Δ (ι₁.app Δ x)))) = _
        rw [show h.app Δ (ι₁.app Δ x) = (q ≫ s).app Δ x from app_congr hh1 Δ x]
        exact congrArg (s.app Δ) (app_congr hqsq Δ x))
    (by
      ext Δ ⟨⟨⟨x, e⟩, he⟩, t⟩
      rcases bd_cases x e he with h' | h'
      · subst h'
        exact (congrArg (q.app Δ) (bdCase_pos h (h ≫ q ≫ s) x t _)).symm
      · subst h'
        refine Eq.trans ?_ (congrArg (q.app Δ) (bdCase_neg h (h ≫ q ≫ s) x t _)).symm
        exact (app_congr hqsq Δ (h.app Δ ((x, t) : (E ⊗ Δ[1]).obj Δ))).symm)
    (by
      ext Δ ⟨x, e⟩
      change q.app Δ (h.app Δ (ι₁.app Δ x)) = q.app Δ (s.app Δ (q.app Δ x))
      rw [show h.app Δ (ι₁.app Δ x) = (q ≫ s).app Δ x from app_congr hh1 Δ x]
      rfl)
  let h2 : E ⊗ Δ[1] ⟶ E := ι₀ ≫ Θ
  have h2a : ι₀ ≫ h2 = 𝟙 E := by
    ext Δ x
    have := app_congr hΘ1 Δ
      ((⟨ι₀.app Δ x, ι₀_mem_bdQ x⟩, (ι₀.app Δ x).2) : ((bdQ E : SSet.{0}) ⊗ Δ[1]).obj Δ)
    exact this.trans ((bdCase_pos _ _ x _ _).trans (app_congr hh0 Δ x))
  have h2b : ι₁ ≫ h2 = q ≫ s := by
    ext Δ x
    have := app_congr hΘ1 Δ
      ((⟨ι₁.app Δ x, ι₁_mem_bdQ x⟩, (ι₀.app Δ x).2) : ((bdQ E : SSet.{0}) ⊗ Δ[1]).obj Δ)
    refine this.trans ((bdCase_neg _ _ x _ _).trans ?_)
    change s.app Δ (q.app Δ (h.app Δ (ι₀.app Δ x))) = _
    rw [show h.app Δ (ι₀.app Δ x) = x from app_congr hh0 Δ x]
    rfl
  have h2c : h2 ≫ q = CartesianMonoidalCategory.fst _ _ ≫ q := by
    ext Δ ⟨x, e⟩
    have := app_congr hΘ3 Δ ((((x, e) : (E ⊗ Δ[1]).obj Δ), (ι₀.app Δ x).2) :
      ((E ⊗ Δ[1]) ⊗ Δ[1]).obj Δ)
    refine this.trans ?_
    change q.app Δ (h.app Δ (ι₀.app Δ x)) = _
    rw [show h.app Δ (ι₀.app Δ x) = x from app_congr hh0 Δ x]
    rfl
  rintro _ _ _ ⟨n⟩
  constructor
  intro a b sq
  obtain ⟨Ξ, hΞ1, -, hΞ3⟩ := rel1 (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex) (a ▷ Δ[1] ≫ h2)
    (b ≫ s) (CartesianMonoidalCategory.fst _ _ ≫ b)
    (by rw [ι₁_comp_assoc, h2b, ← Category.assoc, sq.w, Category.assoc])
    (by
      have e : a ▷ Δ[1] ≫ CartesianMonoidalCategory.fst E Δ[1] =
          CartesianMonoidalCategory.fst _ _ ≫ a := rfl
      have e' : (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι ▷ Δ[1] ≫
          CartesianMonoidalCategory.fst Δ[n] Δ[1] =
          CartesianMonoidalCategory.fst _ _ ≫ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι := rfl
      calc _ = ((∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι ▷ Δ[1] ≫
              CartesianMonoidalCategory.fst Δ[n] Δ[1]) ≫ b := (Category.assoc _ _ _).symm
        _ = CartesianMonoidalCategory.fst _ _ ≫ a ≫ q := by rw [e', Category.assoc, sq.w]
        _ = (a ▷ Δ[1] ≫ CartesianMonoidalCategory.fst E Δ[1]) ≫ q := by rw [e, Category.assoc]
        _ = _ := by rw [Category.assoc, Category.assoc, h2c])
    (by rw [ι₁_fst_assoc, Category.assoc, hs, Category.comp_id])
  exact ⟨⟨{ l := ι₀ ≫ Ξ
            fac_left := by rw [← ι₀_comp_assoc, hΞ1, ι₀_comp_assoc, h2a, Category.comp_id]
            fac_right := by rw [Category.assoc, hΞ3, ι₀_fst_assoc] }⟩⟩

end LemF
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory

section ZornExt

variable {K : Type} [SmallCategory K] {F Z : K ⥤ Type}

def Ext (Z F : K ⥤ Type) (S : Subfunctor F) : Prop :=
  ∀ u : S.toFunctor ⟶ Z, ∃ v : F ⟶ Z, S.ι ≫ v = u

lemma papp_congr {F G : K ⥤ Type} {f g : F ⟶ G} (h : f = g) (k : K) (x : F.obj k) :
    f.app k x = g.app k x := by rw [h]

def mkHom (S : Subfunctor F) (φ : ∀ k (x : F.obj k), x ∈ S.obj k → Z.obj k)
    (nat : ∀ {k k' : K} (f : k ⟶ k') (x : F.obj k) (hx : x ∈ S.obj k),
      φ k' (F.map f x) (S.map f hx) = Z.map f (φ k x hx)) : S.toFunctor ⟶ Z where
  app k := TypeCat.ofHom fun x => φ k x.1 x.2
  naturality k k' f := by
    ext x
    exact nat f x.1 x.2

theorem zorn_ext {I : Type} (T : I → Subfunctor F) (le : I → I → Prop)
    (le_refl : ∀ i, le i i) (le_trans : ∀ {i j k : I}, le i j → le j k → le i k)
    (hT : ∀ {i j : I}, le i j → T i ≤ T j)
    (hsup : ∀ (ι : Type) [Nonempty ι] (c : ι → I), (∀ a b, le (c a) (c b) ∨ le (c b) (c a)) →
      ∃ s, (∀ a, le (c a) s) ∧ T s ≤ ⨆ a, T (c a))
    (hstep : ∀ (i : I) (u : (T i).toFunctor ⟶ Z), T i ≠ ⊤ →
      ∃ (j : I) (u' : (T j).toFunctor ⟶ Z) (h : le i j), ¬ le j i ∧
        Subfunctor.homOfLe (hT h) ≫ u' = u)
    (i₀ : I) : Ext Z F (T i₀) := by
  intro u₀
  let Q := Σ i : I, ((T i).toFunctor ⟶ Z)
  let r : Q → Q → Prop := fun p q => ∃ h : le p.1 q.1, Subfunctor.homOfLe (hT h) ≫ q.2 = p.2
  have r_apply : ∀ {p q : Q} (h : r p q) {k : K} (x : F.obj k) (hx : x ∈ (T p.1).obj k),
      q.2.app k ⟨x, hT h.1 k hx⟩ = p.2.app k ⟨x, hx⟩ := by
    rintro p q ⟨h, e⟩ k x hx
    exact papp_congr e k ⟨x, hx⟩
  have r_trans : ∀ {p q s : Q}, r p q → r q s → r p s := by
    rintro p q s ⟨h, e⟩ ⟨h', e'⟩
    exact ⟨le_trans h h', by rw [← e, ← e']; rfl⟩
  let base : Q := ⟨i₀, u₀⟩
  let P := {p : Q // r base p}
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded (r := fun p q : P => r p.1 q.1) (by
    intro c hc
    by_cases hne : c.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have : Nonempty c := ⟨⟨p₀, hp₀⟩⟩
      obtain ⟨s, hs1, hs2⟩ := hsup c (fun a => a.1.1.1) (fun a b => by
        by_cases hab : a.1 = b.1
        · rw [hab]; exact Or.inl (le_refl _)
        · rcases hc a.2 b.2 hab with h | h
          · exact Or.inl h.1
          · exact Or.inr h.1)
      have hmem : ∀ k (x : F.obj k), x ∈ (T s).obj k → ∃ a : c, x ∈ (T a.1.1.1).obj k := by
        intro k x hx
        have := hs2 k hx
        rw [Subfunctor.iSup_obj] at this
        exact Set.mem_iUnion.1 this
      have compat : ∀ (a b : c) k (x : F.obj k) (hx : x ∈ (T a.1.1.1).obj k)
          (hx' : x ∈ (T b.1.1.1).obj k), a.1.1.2.app k ⟨x, hx⟩ = b.1.1.2.app k ⟨x, hx'⟩ := by
        intro a b k x hx hx'
        by_cases hab : a.1 = b.1
        · obtain ⟨a, ha⟩ := a
          obtain ⟨b, hb⟩ := b
          simp only at hab
          subst hab
          rfl
        · rcases hc a.2 b.2 hab with h | h
          · exact (r_apply h x hx).symm
          · exact r_apply h x hx'
      let u : (T s).toFunctor ⟶ Z := mkHom _
        (fun k x hx => (hmem k x hx).choose.1.1.2.app k ⟨x, (hmem k x hx).choose_spec⟩)
        (fun {k k'} f x hx => by
          have h1 := (hmem k x hx).choose_spec
          rw [compat _ (hmem k x hx).choose k' (F.map f x) _
            ((T (hmem k x hx).choose.1.1.1).map f h1)]
          exact ConcreteCategory.congr_hom ((hmem k x hx).choose.1.1.2.naturality f) ⟨x, h1⟩)
      have hle : ∀ a : c, r a.1.1 ⟨s, u⟩ := fun a => ⟨hs1 a, by
        ext k ⟨x, hx⟩
        exact compat _ a k x _ hx⟩
      exact ⟨⟨⟨s, u⟩, r_trans p₀.2 (hle ⟨p₀, hp₀⟩)⟩, fun a ha => hle ⟨a, ha⟩⟩
    · exact ⟨⟨base, le_refl _, rfl⟩, fun a ha => (hne ⟨a, ha⟩).elim⟩)
    (fun h1 h2 => r_trans h1 h2)
  have htop : T m.1.1 = ⊤ := by
    by_contra hne
    obtain ⟨j, u', h, hnle, he⟩ := hstep m.1.1 m.1.2 hne
    have hma : r m.1 ⟨j, u'⟩ := ⟨h, he⟩
    obtain ⟨h', -⟩ := hm ⟨⟨j, u'⟩, r_trans m.2 hma⟩ hma
    exact hnle h'
  have hx : ∀ k (x : F.obj k), x ∈ (T m.1.1).obj k := fun k x => by rw [htop]; trivial
  refine ⟨{ app := fun k => TypeCat.ofHom fun x => m.1.2.app k ⟨x, hx k x⟩
            naturality := fun k k' f => by
              ext x
              exact ConcreteCategory.congr_hom (m.1.2.naturality f) ⟨x, hx k x⟩ }, ?_⟩
  ext k ⟨x, hx0⟩
  exact r_apply m.2 x hx0

end ZornExt
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory

section NFsec

variable {K : Type} [SmallCategory K]

structure Gen (K : Type) [SmallCategory K] where
  ι : Type
  C : ι → (K ⥤ Type)
  D : ∀ a, Subfunctor (C a)

inductive NF (G : Gen K) (Y : K ⥤ Type) : K → Type
  | inl {k : K} (y : Y.obj k) : NF G Y k
  | cell {k : K} (a : G.ι) (u : ∀ (k' : K) (c : (G.C a).obj k'), c ∈ (G.D a).obj k' → NF G Y k')
      (c : (G.C a).obj k) (hc : c ∉ (G.D a).obj k) : NF G Y k

variable {G : Gen K} {Y Y' : K ⥤ Type}

open Classical in
noncomputable def NF.act {k k' : K} (f : k ⟶ k') : NF G Y k → NF G Y k'
  | .inl y => .inl (Y.map f y)
  | .cell a u c _ => if h : (G.C a).map f c ∈ (G.D a).obj k' then u k' _ h
      else .cell a u ((G.C a).map f c) h

def NF.WF : ∀ {k : K}, NF G Y k → Prop
  | _, .inl _ => True
  | _, .cell a u _ _ => (∀ k' c' h, NF.WF (u k' c' h)) ∧
      (∀ (k' k'' : K) (f : k' ⟶ k'') (c' : (G.C a).obj k') (h : c' ∈ (G.D a).obj k'),
        NF.act f (u k' c' h) = u k'' ((G.C a).map f c') ((G.D a).map f h))

lemma NF.cell_congr {k : K} (a : G.ι) (u) {c c' : (G.C a).obj k} (h : c = c') (hc hc') :
    (NF.cell a u c hc : NF G Y k) = NF.cell a u c' hc' := by subst h; rfl

lemma NF.u_congr {a : G.ι}
    (u : ∀ (k' : K) (c : (G.C a).obj k'), c ∈ (G.D a).obj k' → NF G Y k') {k : K}
    {c c' : (G.C a).obj k} (h : c = c') (hc hc') : u k c hc = u k c' hc' := by subst h; rfl

lemma NF.act_cell_pos {k k' : K} (f : k ⟶ k') (a : G.ι) (u) (c : (G.C a).obj k) (hc)
    (h : (G.C a).map f c ∈ (G.D a).obj k') :
    NF.act f (NF.cell a u c hc : NF G Y k) = u k' _ h := dif_pos h

lemma NF.act_cell_neg {k k' : K} (f : k ⟶ k') (a : G.ι) (u) (c : (G.C a).obj k) (hc)
    (h : (G.C a).map f c ∉ (G.D a).obj k') :
    NF.act f (NF.cell a u c hc : NF G Y k) = NF.cell a u _ h := dif_neg h

lemma NF.act_id {k : K} (t : NF G Y k) : NF.act (𝟙 k) t = t := by
  cases t with
  | inl y => exact congrArg NF.inl (by simp)
  | cell a u c hc =>
    have e : (G.C a).map (𝟙 k) c = c := by simp
    rw [NF.act_cell_neg _ _ _ _ _ (by rw [e]; exact hc)]
    exact NF.cell_congr a u e _ _

lemma NF.WF_act {k k' : K} (f : k ⟶ k') (t : NF G Y k) (ht : t.WF) : (NF.act f t).WF := by
  cases t with
  | inl y => trivial
  | cell a u c hc =>
    by_cases h : (G.C a).map f c ∈ (G.D a).obj k'
    · rw [NF.act_cell_pos _ _ _ _ _ h]; exact ht.1 _ _ _
    · rw [NF.act_cell_neg _ _ _ _ _ h]; exact ht

lemma NF.act_comp {k k' k'' : K} (f : k ⟶ k') (g : k' ⟶ k'') (t : NF G Y k) (ht : t.WF) :
    NF.act (f ≫ g) t = NF.act g (NF.act f t) := by
  cases t with
  | inl y => exact congrArg NF.inl (by simp)
  | cell a u c hc =>
    have e : (G.C a).map (f ≫ g) c = (G.C a).map g ((G.C a).map f c) := by simp
    by_cases h : (G.C a).map f c ∈ (G.D a).obj k'
    · rw [NF.act_cell_pos _ _ _ _ _ h, ht.2 _ _ g _ h,
        NF.act_cell_pos _ _ _ _ _ (by rw [e]; exact (G.D a).map g h)]
      exact NF.u_congr u e _ _
    · rw [NF.act_cell_neg _ _ _ _ _ h]
      by_cases h' : (G.C a).map g ((G.C a).map f c) ∈ (G.D a).obj k''
      · rw [NF.act_cell_pos _ _ _ _ _ h', NF.act_cell_pos _ _ _ _ _ (by rw [e]; exact h')]
        exact NF.u_congr u e _ _
      · rw [NF.act_cell_neg _ _ _ _ _ h', NF.act_cell_neg _ _ _ _ _ (by rw [e]; exact h')]
        exact NF.cell_congr a u e _ _

noncomputable def RObj (G : Gen K) (Y : K ⥤ Type) : K ⥤ Type where
  obj k := {t : NF G Y k // t.WF}
  map f := TypeCat.ofHom fun t => ⟨NF.act f t.1, NF.WF_act f t.1 t.2⟩
  map_id k := by
    ext t
    exact NF.act_id t.1
  map_comp f g := by
    ext t
    exact NF.act_comp f g t.1 t.2

lemma RObj_map_val {k k' : K} (f : k ⟶ k') (t : (RObj G Y).obj k) :
    ((RObj G Y).map f t).1 = NF.act f t.1 := rfl

noncomputable def Rη (G : Gen K) (Y : K ⥤ Type) : Y ⟶ RObj G Y where
  app k := TypeCat.ofHom fun y => ⟨NF.inl y, trivial⟩
  naturality k k' f := by
    ext y
    exact Subtype.ext rfl

def NF.map (φ : Y ⟶ Y') : ∀ {k : K}, NF G Y k → NF G Y' k
  | _, .inl y => .inl (φ.app _ y)
  | _, .cell a u c hc => .cell a (fun k' c' h => NF.map φ (u k' c' h)) c hc

lemma NF.map_act (φ : Y ⟶ Y') {k k' : K} (f : k ⟶ k') (t : NF G Y k) :
    NF.map φ (NF.act f t) = NF.act f (NF.map φ t) := by
  cases t with
  | inl y => exact congrArg NF.inl (ConcreteCategory.congr_hom (φ.naturality f) y)
  | cell a u c hc =>
    by_cases h : (G.C a).map f c ∈ (G.D a).obj k'
    · rw [NF.act_cell_pos _ _ _ _ _ h]
      exact (NF.act_cell_pos f a (fun k' c' h => NF.map φ (u k' c' h)) c hc h).symm
    · rw [NF.act_cell_neg _ _ _ _ _ h]
      exact (NF.act_cell_neg f a (fun k' c' h => NF.map φ (u k' c' h)) c hc h).symm

lemma NF.WF_map (φ : Y ⟶ Y') {k : K} (t : NF G Y k) (ht : t.WF) : (NF.map φ t).WF := by
  induction t with
  | inl y => trivial
  | cell a u c hc ih =>
    exact ⟨fun k' c' h => ih k' c' h (ht.1 k' c' h), fun k' k'' f c' h => by
      rw [← NF.map_act, ht.2]⟩

lemma NF.map_id {k : K} (t : NF G Y k) : NF.map (𝟙 Y) t = t := by
  induction t with
  | inl y => rfl
  | cell a u c hc ih =>
    exact congrArg (fun v => NF.cell a v c hc) (funext fun k' => funext fun c' => funext fun h =>
      ih k' c' h)

lemma NF.map_comp {Y'' : K ⥤ Type} (φ : Y ⟶ Y') (ψ : Y' ⟶ Y'') {k : K} (t : NF G Y k) :
    NF.map (φ ≫ ψ) t = NF.map ψ (NF.map φ t) := by
  induction t with
  | inl y => rfl
  | cell a u c hc ih =>
    exact congrArg (fun v => NF.cell a v c hc) (funext fun k' => funext fun c' => funext fun h =>
      ih k' c' h)

lemma NF.map_injective (φ : Y ⟶ Y') (hφ : ∀ k, Function.Injective (φ.app k)) {k : K}
    (t t' : NF G Y k) (h : NF.map φ t = NF.map φ t') : t = t' := by
  induction t with
  | inl y =>
    cases t' with
    | inl y' => exact congrArg NF.inl (hφ _ (NF.inl.inj h))
    | cell a u c hc => cases h
  | cell a u c hc ih =>
    cases t' with
    | inl y' => cases h
    | cell a' u' c' hc' =>
      obtain ⟨rfl, hu, rfl⟩ := NF.cell.inj h
      have : u = u' := funext fun k' => funext fun c'' => funext fun h' =>
        ih k' c'' h' _ (congrFun (congrFun (congrFun (eq_of_heq hu) k') c'') h')
      subst this
      rfl

noncomputable def RMap (G : Gen K) (φ : Y ⟶ Y') : RObj G Y ⟶ RObj G Y' where
  app k := TypeCat.ofHom fun t => ⟨NF.map φ t.1, NF.WF_map φ t.1 t.2⟩
  naturality k k' f := by
    ext t
    exact Subtype.ext (NF.map_act φ f t.1)

end NFsec
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory

section LLP

variable {K : Type} [SmallCategory K]

def prodF (F P : K ⥤ Type) : K ⥤ Type where
  obj k := F.obj k × P.obj k
  map f := TypeCat.ofHom fun x => (F.map f x.1, P.map f x.2)
  map_id k := by ext x <;> simp
  map_comp f g := by ext x <;> simp

def boxS {F P : K ⥤ Type} (S : Subfunctor F) (M : Subfunctor P) : Subfunctor (prodF F P) where
  obj k := {x | x.1 ∈ S.obj k ∨ x.2 ∈ M.obj k}
  map f _ hx := hx.imp (fun h => S.map f h) (fun h => M.map f h)

def prodMap {F F' : K ⥤ Type} (φ : F ⟶ F') (P : K ⥤ Type) : prodF F P ⟶ prodF F' P where
  app k := TypeCat.ofHom fun x => (φ.app k x.1, x.2)
  naturality k k' f := by
    ext x
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (φ.naturality f) x.1
    · rfl

variable {G : Gen K} {Y P Z : K ⥤ Type}

open Classical in
noncomputable def cellFun (a : G.ι)
    (u : ∀ (k' : K) (c : (G.C a).obj k'), c ∈ (G.D a).obj k' → NF G Y k')
    (hw : ∀ k' c' h, (u k' c' h).WF)
    (hn : ∀ (k' k'' : K) (f : k' ⟶ k'') (c' : (G.C a).obj k') (h : c' ∈ (G.D a).obj k'),
      NF.act f (u k' c' h) = u k'' ((G.C a).map f c') ((G.D a).map f h))
    (k : K) (c : (G.C a).obj k) : (RObj G Y).obj k :=
  if h : c ∈ (G.D a).obj k then ⟨u k c h, hw k c h⟩ else ⟨NF.cell a u c h, ⟨hw, hn⟩⟩

lemma cellFun_pos (a : G.ι) (u) (hw) (hn) {k : K} (c : (G.C a).obj k) (h : c ∈ (G.D a).obj k) :
    cellFun (Y := Y) a u hw hn k c = ⟨u k c h, hw k c h⟩ := dif_pos h

lemma cellFun_neg (a : G.ι) (u) (hw) (hn) {k : K} (c : (G.C a).obj k) (h : c ∉ (G.D a).obj k) :
    cellFun (Y := Y) a u hw hn k c = ⟨NF.cell a u c h, ⟨hw, hn⟩⟩ := dif_neg h

noncomputable def cellMap (a : G.ι)
    (u : ∀ (k' : K) (c : (G.C a).obj k'), c ∈ (G.D a).obj k' → NF G Y k')
    (hw : ∀ k' c' h, (u k' c' h).WF)
    (hn : ∀ (k' k'' : K) (f : k' ⟶ k'') (c' : (G.C a).obj k') (h : c' ∈ (G.D a).obj k'),
      NF.act f (u k' c' h) = u k'' ((G.C a).map f c') ((G.D a).map f h)) :
    G.C a ⟶ RObj G Y where
  app k := TypeCat.ofHom (cellFun a u hw hn k)
  naturality k k' f := by
    ext c
    apply Subtype.ext
    change (cellFun a u hw hn k' ((G.C a).map f c)).1 = NF.act f (cellFun a u hw hn k c).1
    by_cases h : c ∈ (G.D a).obj k
    · have h2 : (G.C a).map f c ∈ (G.D a).obj k' := (G.D a).map f h
      rw [cellFun_pos a u hw hn c h, cellFun_pos a u hw hn _ h2]
      exact (hn _ _ f c h).symm
    · rw [cellFun_neg a u hw hn c h]
      by_cases h' : (G.C a).map f c ∈ (G.D a).obj k'
      · rw [cellFun_pos a u hw hn _ h']; exact (NF.act_cell_pos f a u c h h').symm
      · rw [cellFun_neg a u hw hn _ h']; exact (NF.act_cell_neg f a u c h h').symm

lemma cellMap_pos (a : G.ι) (u) (hw) (hn) {k : K} (c : (G.C a).obj k) (h : c ∈ (G.D a).obj k) :
    (cellMap (Y := Y) a u hw hn).app k c = ⟨u k c h, hw k c h⟩ := dif_pos h

lemma cellMap_neg (a : G.ι) (u) (hw) (hn) {k : K} (c : (G.C a).obj k) (h : c ∉ (G.D a).obj k) :
    (cellMap (Y := Y) a u hw hn).app k c = ⟨NF.cell a u c h, ⟨hw, hn⟩⟩ := dif_neg h

def Closed (X : Subfunctor (RObj G Y)) : Prop :=
  Subfunctor.range (Rη G Y) ≤ X ∧
  ∀ (k : K) (a : G.ι) (u) (c : (G.C a).obj k) (hc) (hw : (NF.cell a u c hc : NF G Y k).WF),
    (⟨NF.cell a u c hc, hw⟩ : (RObj G Y).obj k) ∈ X.obj k →
    Subfunctor.range (cellMap a u hw.1 hw.2) ≤ X

lemma closed_range : Closed (Subfunctor.range (Rη G Y)) := by
  refine ⟨le_rfl, fun k a u c hc hw hm => ?_⟩
  obtain ⟨y, hy⟩ := hm
  have := congrArg Subtype.val hy
  cases this

lemma closed_iSup {ι : Type} [Nonempty ι] (X : ι → Subfunctor (RObj G Y))
    (hX : ∀ i, Closed (X i)) : Closed (⨆ i, X i) := by
  refine ⟨(hX (Classical.arbitrary ι)).1.trans (le_iSup X _), fun k a u c hc hw hm => ?_⟩
  rw [Subfunctor.iSup_obj] at hm
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hm
  exact ((hX i).2 k a u c hc hw hi).trans (le_iSup X i)

open Classical in
theorem zLLP (M : Subfunctor P) (hG : ∀ a, Ext Z (prodF (G.C a) P) (boxS (G.D a) M)) :
    Ext Z (prodF (RObj G Y) P) (boxS (Subfunctor.range (Rη G Y)) M) := by
  let I := {X : Subfunctor (RObj G Y) // Closed X}
  refine zorn_ext (I := I) (fun X => boxS X.1 M) (fun X X' => X.1 ≤ X'.1) (fun _ => le_rfl)
    (fun h h' => h.trans h') (fun h k x hx => hx.imp (fun h' => h k h') id) ?_ ?_
    ⟨_, closed_range⟩
  · intro ι _ c _
    refine ⟨⟨⨆ a, (c a).1, closed_iSup _ (fun a => (c a).2)⟩, fun a => le_iSup (fun a => (c a).1) a,
      fun k x hx => ?_⟩
    rw [Subfunctor.iSup_obj]
    rcases hx with h | h
    · have h' : x.1 ∈ (⨆ a, (c a).1).obj k := h
      rw [Subfunctor.iSup_obj] at h'
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 h'
      exact Set.mem_iUnion.2 ⟨a, Or.inl ha⟩
    · exact Set.mem_iUnion.2 ⟨Classical.arbitrary ι, Or.inr h⟩
  · rintro ⟨X, hX⟩ uT hne
    have hex : ∃ (k : K) (a : G.ι) (u : _) (c : (G.C a).obj k) (hc : _)
        (hw : (NF.cell a u c hc : NF G Y k).WF),
        (∀ k' c' h, (⟨u k' c' h, hw.1 k' c' h⟩ : (RObj G Y).obj k') ∈ X.obj k') ∧
        (⟨NF.cell a u c hc, hw⟩ : (RObj G Y).obj k) ∉ X.obj k := by
      by_contra hno
      have hall : ∀ (k : K) (t : NF G Y k) (ht : t.WF),
          (⟨t, ht⟩ : (RObj G Y).obj k) ∈ X.obj k := by
        intro k t
        induction t with
        | inl y => exact fun ht => hX.1 _ ⟨y, rfl⟩
        | cell a u c hc ih =>
          intro ht
          by_contra hn
          exact hno ⟨_, a, u, c, hc, ht, fun k' c' h => ih k' c' h _, hn⟩
      apply hne
      ext k ⟨⟨t, ht⟩, p⟩
      exact ⟨fun _ => trivial, fun _ => Or.inl (hall k t ht)⟩
    obtain ⟨k₀, a, u, c₀, hc₀, hw, hsub, hnot⟩ := hex
    let ℓ := cellMap a u hw.1 hw.2
    have f1 : ∀ k (c : (G.C a).obj k), c ∈ (G.D a).obj k → ℓ.app k c ∈ X.obj k := fun k c h => by
      rw [cellMap_pos a u hw.1 hw.2 c h]; exact hsub k c h
    have f2 : ∀ k (c : (G.C a).obj k), ℓ.app k c ∈ X.obj k → c ∈ (G.D a).obj k := by
      intro k c hin
      by_contra h
      rw [cellMap_neg a u hw.1 hw.2 c h] at hin
      exact hnot (hX.2 k a u c h ⟨hw.1, hw.2⟩ hin k₀ ⟨c₀, cellMap_neg a u hw.1 hw.2 c₀ hc₀⟩)
    have f3 : ∀ k (c₁ c₂ : (G.C a).obj k), ℓ.app k c₁ = ℓ.app k c₂ → ℓ.app k c₁ ∉ X.obj k →
        c₁ = c₂ := by
      intro k c₁ c₂ he hn
      have h1 : c₁ ∉ (G.D a).obj k := fun h => hn (f1 k c₁ h)
      have h2 : c₂ ∉ (G.D a).obj k := fun h => hn (he ▸ f1 k c₂ h)
      rw [cellMap_neg a u hw.1 hw.2 c₁ h1, cellMap_neg a u hw.1 hw.2 c₂ h2] at he
      obtain ⟨-, -, h3⟩ := NF.cell.inj (congrArg Subtype.val he)
      exact eq_of_heq h3
    let w : (boxS (G.D a) M).toFunctor ⟶ Z :=
      Subfunctor.lift ((boxS (G.D a) M).ι ≫ prodMap ℓ P) (by
        rintro k _ ⟨⟨x, hx⟩, rfl⟩
        exact hx.imp (fun h => f1 k _ h) id) ≫ uT
    obtain ⟨μ, hμ⟩ := hG a w
    have cons : ∀ k (c : (G.C a).obj k) (p : P.obj k) (h0 : ℓ.app k c ∈ X.obj k ∨ p ∈ M.obj k),
        uT.app k ⟨(ℓ.app k c, p), h0⟩ = μ.app k (c, p) := fun k c p h0 =>
      (papp_congr hμ k ⟨(c, p), h0.imp (f2 k c) id⟩).symm
    let X' := X ⊔ Subfunctor.range ℓ
    have hX' : Closed X' := by
      refine ⟨hX.1.trans le_sup_left, fun k a' u' c' hc' hw' hm => ?_⟩
      rcases hm with hm | ⟨c, hm⟩
      · exact (hX.2 k a' u' c' hc' hw' hm).trans le_sup_left
      · by_cases hcD : c ∈ (G.D a).obj k
        · exact (hX.2 k a' u' c' hc' hw' (hm ▸ f1 k c hcD)).trans le_sup_left
        · rw [cellMap_neg a u hw.1 hw.2 c hcD] at hm
          obtain ⟨rfl, h2, -⟩ := NF.cell.inj (congrArg Subtype.val hm)
          obtain rfl := eq_of_heq h2
          exact le_sup_right
    have hcell : ∀ k (x : (prodF (RObj G Y) P).obj k), x ∈ (boxS X' M).obj k →
        ¬ (x.1 ∈ X.obj k ∨ x.2 ∈ M.obj k) → ∃ c, ℓ.app k c = x.1 := by
      rintro k x (hx | hx) h0
      · rcases hx with hx | hx
        · exact (h0 (Or.inl hx)).elim
        · exact hx
      · exact (h0 (Or.inr hx)).elim
    let φ : ∀ k (x : (prodF (RObj G Y) P).obj k), x ∈ (boxS X' M).obj k → Z.obj k :=
      fun k x hx => if h0 : x.1 ∈ X.obj k ∨ x.2 ∈ M.obj k then uT.app k ⟨x, h0⟩
        else μ.app k ((hcell k x hx h0).choose, x.2)
    have φpos : ∀ k (x : (prodF (RObj G Y) P).obj k) (hx : x ∈ (boxS X' M).obj k)
        (h0 : x.1 ∈ X.obj k ∨ x.2 ∈ M.obj k),
        φ k x hx = uT.app k (⟨x, h0⟩ : (boxS X M).toFunctor.obj k) :=
      fun k x hx h0 => dif_pos h0
    have φneg : ∀ k x hx (h0 : ¬ (x.1 ∈ X.obj k ∨ x.2 ∈ M.obj k)) (c : (G.C a).obj k),
        ℓ.app k c = x.1 → φ k x hx = μ.app k (c, x.2) := by
      intro k x hx h0 c hc
      have := (hcell k x hx h0).choose_spec
      have e1 : φ k x hx = μ.app k ((hcell k x hx h0).choose, x.2) := dif_neg h0
      have e2 : (hcell k x hx h0).choose = c :=
        f3 k _ c (this.trans hc.symm) (by rw [this]; exact fun h => h0 (Or.inl h))
      rw [e1, e2]
    refine ⟨⟨X', hX'⟩, mkHom _ φ ?_, le_sup_left, fun h =>
      hnot (h k₀ (Or.inr ⟨c₀, cellMap_neg a u hw.1 hw.2 c₀ hc₀⟩)), ?_⟩
    · intro k k' f x hx
      by_cases h0 : x.1 ∈ X.obj k ∨ x.2 ∈ M.obj k
      · have h0' : ((prodF (RObj G Y) P).map f x).1 ∈ X.obj k' ∨
            ((prodF (RObj G Y) P).map f x).2 ∈ M.obj k' :=
          h0.imp (fun h => X.map f h) (fun h => M.map f h)
        rw [φpos k' _ ((boxS X' M).map f hx) h0', φpos k x hx h0]
        exact ConcreteCategory.congr_hom (uT.naturality f) ⟨x, h0⟩
      · obtain ⟨c, hc⟩ := hcell k x hx h0
        rw [φneg k x hx h0 c hc]
        have hc' : ℓ.app k' ((G.C a).map f c) = ((prodF (RObj G Y) P).map f x).1 :=
          (ConcreteCategory.congr_hom (ℓ.naturality f) c).trans
            (congrArg ((RObj G Y).map f) hc)
        have hμn : μ.app k' (((G.C a).map f c, P.map f x.2) : (prodF (G.C a) P).obj k') =
            Z.map f (μ.app k (c, x.2)) :=
          ConcreteCategory.congr_hom (μ.naturality f) ((c, x.2) : (prodF (G.C a) P).obj k)
        by_cases h0' : ((prodF (RObj G Y) P).map f x).1 ∈ X.obj k' ∨
            ((prodF (RObj G Y) P).map f x).2 ∈ M.obj k'
        · rw [φpos k' _ ((boxS X' M).map f hx) h0', ← hμn]
          have := cons k' ((G.C a).map f c) (P.map f x.2) (by rw [hc']; exact h0')
          refine Eq.trans ?_ this
          congr 1
          exact Subtype.ext (Prod.ext hc'.symm rfl)
        · rw [φneg k' _ ((boxS X' M).map f hx) h0' _ hc', ← hμn]
          rfl
    · ext k ⟨x, hx⟩
      exact φpos k x (hx.imp (fun h => Or.inl h) id) hx

end LLP
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Interface

variable {J : Type} [SmallCategory J]

abbrev KJ (J : Type) [SmallCategory J] : Type := J × SimplexCategoryᵒᵖ

def unc (X : J ⥤ SSet.{0}) : KJ J ⥤ Type where
  obj k := (X.obj k.1).obj k.2
  map {k k'} f := TypeCat.ofHom fun x => (X.map f.1).app k'.2 ((X.obj k.1).map f.2 x)
  map_id k := by
    ext x
    simp
  map_comp {k k' k''} f g := by
    ext x
    have nat : ∀ y, (X.map f.1).app k''.2 ((X.obj k.1).map g.2 y) =
        (X.obj k'.1).map g.2 ((X.map f.1).app k'.2 y) := fun y =>
      ConcreteCategory.congr_hom ((X.map f.1).naturality g.2) y
    change (X.map (f.1 ≫ g.1)).app k''.2 ((X.obj k.1).map (f.2 ≫ g.2) x) =
      (X.map g.1).app k''.2 ((X.obj k'.1).map g.2 ((X.map f.1).app k'.2 ((X.obj k.1).map f.2 x)))
    rw [← nat, X.map_comp, Functor.map_comp_apply]
    rfl

lemma unc_map_apply (X : J ⥤ SSet.{0}) {k k' : KJ J} (f : k ⟶ k') (x : (unc X).obj k) :
    (unc X).map f x = (X.map f.1).app k'.2 ((X.obj k.1).map f.2 x) := rfl

def uncMap {X Y : J ⥤ SSet.{0}} (φ : X ⟶ Y) : unc X ⟶ unc Y where
  app k := (φ.app k.1).app k.2
  naturality {k k'} f := by
    ext x
    have h1 : (φ.app k.1).app k'.2 ((X.obj k.1).map f.2 x) =
        (Y.obj k.1).map f.2 ((φ.app k.1).app k.2 x) :=
      ConcreteCategory.congr_hom ((φ.app k.1).naturality f.2) x
    have h2 : (φ.app k'.1).app k'.2 ((X.map f.1).app k'.2 ((X.obj k.1).map f.2 x)) =
        (Y.map f.1).app k'.2 ((φ.app k.1).app k'.2 ((X.obj k.1).map f.2 x)) :=
      app_congr (φ.naturality f.1) k'.2 _
    change (φ.app k'.1).app k'.2 ((X.map f.1).app k'.2 ((X.obj k.1).map f.2 x)) =
      (Y.map f.1).app k'.2 ((Y.obj k.1).map f.2 ((φ.app k.1).app k.2 x))
    rw [h2, h1]

def sl (F : KJ J ⥤ Type) (j : J) : SSet.{0} where
  obj Δ := F.obj (j, Δ)
  map θ := F.map (Prod.mkHom (𝟙 j) θ)
  map_id Δ := F.map_id (j, Δ)
  map_comp θ θ' := by
    rw [← F.map_comp]
    congr 1
    ext <;> simp

def cur (F : KJ J ⥤ Type) : J ⥤ SSet.{0} where
  obj j := sl F j
  map {j j'} f :=
    { app := fun Δ => F.map (Prod.mkHom f (𝟙 Δ))
      naturality := fun Δ Δ' θ => by
        change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
        rw [← F.map_comp, ← F.map_comp]
        congr 1
        ext <;> simp }
  map_id j := by
    ext Δ : 2
    exact congrArg ConcreteCategory.hom (F.map_id (j, Δ))
  map_comp f g := by
    ext Δ : 2
    refine congrArg ConcreteCategory.hom ?_
    change F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp]
    congr 1

def slSub {F : KJ J ⥤ Type} (T : Subfunctor F) (j : J) : (sl F j).Subcomplex where
  obj Δ := T.obj (j, Δ)
  map θ := T.map (Prod.mkHom (𝟙 j) θ)

def pb (L : SSet.{0}) : KJ J ⥤ Type where
  obj k := L.obj k.2
  map f := L.map f.2
  map_id k := L.map_id k.2
  map_comp f g := L.map_comp f.2 g.2

def pbSub {L : SSet.{0}} (M : L.Subcomplex) : Subfunctor (pb (J := J) L) where
  obj k := M.obj k.2
  map f := M.map f.2


def toCur {Y : J ⥤ SSet.{0}} {F : KJ J ⥤ Type} (ψ : unc Y ⟶ F) : Y ⟶ cur F where
  app j :=
    { app := fun Δ => ψ.app (j, Δ)
      naturality := fun Δ Δ' θ => by
        ext y
        have := ConcreteCategory.congr_hom (ψ.naturality (Prod.mkHom (𝟙 j) θ : (j, Δ) ⟶ (j, Δ'))) y
        refine Eq.trans ?_ this
        change ψ.app (j, Δ') ((Y.obj j).map θ y) =
          ψ.app (j, Δ') ((Y.map (𝟙 j)).app Δ' ((Y.obj j).map θ y))
        rw [Y.map_id]; rfl }
  naturality j j' f := by
    ext Δ y
    have := ConcreteCategory.congr_hom (ψ.naturality (Prod.mkHom f (𝟙 Δ) : (j, Δ) ⟶ (j', Δ))) y
    refine Eq.trans ?_ this
    change ψ.app (j', Δ) ((Y.map f).app Δ y) =
      ψ.app (j', Δ) ((Y.map f).app Δ ((Y.obj j).map (𝟙 Δ) y))
    rw [(Y.obj j).map_id]; rfl

def ofCur {Z : J ⥤ SSet.{0}} {F : KJ J ⥤ Type} (ψ : F ⟶ unc Z) : cur F ⟶ Z where
  app j :=
    { app := fun Δ => ψ.app (j, Δ)
      naturality := fun Δ Δ' θ => by
        ext y
        have := ConcreteCategory.congr_hom (ψ.naturality (Prod.mkHom (𝟙 j) θ : (j, Δ) ⟶ (j, Δ'))) y
        refine this.trans ?_
        change (Z.map (𝟙 j)).app Δ' ((Z.obj j).map θ (ψ.app (j, Δ) y)) = _
        rw [Z.map_id]; rfl }
  naturality j j' f := by
    ext Δ y
    have := ConcreteCategory.congr_hom (ψ.naturality (Prod.mkHom f (𝟙 Δ) : (j, Δ) ⟶ (j', Δ))) y
    refine this.trans ?_
    change (Z.map f).app Δ ((Z.obj j).map (𝟙 Δ) (ψ.app (j, Δ) y)) = _
    rw [(Z.obj j).map_id]; rfl

def unCur {Z : J ⥤ SSet.{0}} {F : KJ J ⥤ Type} (v : cur F ⟶ Z) : F ⟶ unc Z where
  app k := (v.app k.1).app k.2
  naturality {k k'} f := by
    ext y
    have e : f = (Prod.mkHom (𝟙 k.1) f.2 : k ⟶ (k.1, k'.2)) ≫
        (Prod.mkHom f.1 (𝟙 k'.2) : (k.1, k'.2) ⟶ k') := by ext <;> simp
    have h1 : (v.app k.1).app k'.2 (F.map (Prod.mkHom (𝟙 k.1) f.2 : k ⟶ (k.1, k'.2)) y) =
        (Z.obj k.1).map f.2 ((v.app k.1).app k.2 y) :=
      ConcreteCategory.congr_hom ((v.app k.1).naturality f.2) y
    have h2 : (v.app k'.1).app k'.2 (F.map (Prod.mkHom f.1 (𝟙 k'.2) : (k.1, k'.2) ⟶ k')
        (F.map (Prod.mkHom (𝟙 k.1) f.2 : k ⟶ (k.1, k'.2)) y)) =
        (Z.map f.1).app k'.2 ((v.app k.1).app k'.2
          (F.map (Prod.mkHom (𝟙 k.1) f.2 : k ⟶ (k.1, k'.2)) y)) :=
      app_congr (v.naturality f.1) k'.2 _
    change (v.app k'.1).app k'.2 (F.map f y) =
      (Z.map f.1).app k'.2 ((Z.obj k.1).map f.2 ((v.app k.1).app k.2 y))
    rw [← h1, ← h2]
    conv_lhs => rw [e]
    rw [Functor.map_comp_apply]

lemma unCur_ofCur {Z : J ⥤ SSet.{0}} {F : KJ J ⥤ Type} (ψ : F ⟶ unc Z) : unCur (ofCur ψ) = ψ := rfl

end Interface
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet

section Bridge

variable {J : Type} [SmallCategory J]

def curMap {F F' : KJ J ⥤ Type} (φ : F ⟶ F') : cur F ⟶ cur F' where
  app j :=
    { app := fun Δ => φ.app (j, Δ)
      naturality := fun Δ Δ' θ => φ.naturality _ }
  naturality j j' f := by
    ext Δ : 2
    exact congrArg ConcreteCategory.hom (φ.naturality _)

lemma bridge {F : KJ J ⥤ Type} (T : Subfunctor F) {Z : J ⥤ SSet.{0}}
    (hZ : SimplicialPresheaf.injectiveFibrations J (Limits.terminal.from Z))
    (hT : ∀ j, hwe (slSub T j).ι) : Ext (unc Z) F T := by
  intro u
  have hcof : SimplicialPresheaf.injectiveCofibrations J (curMap T.ι) := fun j =>
    inferInstanceAs (Mono (slSub T j).ι)
  have hw : SimplicialPresheaf.injectiveWeakEquivalences J (curMap T.ι) := fun j => hT j
  have := hZ (curMap T.ι) ⟨hcof, hw⟩
  have sq : CommSq (ofCur u) (curMap T.ι) (Limits.terminal.from Z) (Limits.terminal.from _) :=
    ⟨Limits.terminal.hom_ext _ _⟩
  exact ⟨unCur sq.lift, congrArg unCur sq.fac_left⟩

lemma slSub_boxS {F : KJ J ⥤ Type} {L : SSet.{0}} (S : Subfunctor F) (M : L.Subcomplex) (j : J) :
    (slSub (boxS S (pbSub M)) j : (sl F j ⊗ L).Subcomplex) = (slSub S j).unionProd M := by
  ext Δ ⟨x, l⟩
  refine Iff.trans ?_ (Subcomplex.mem_unionProd_iff (slSub S j) M (n := Δ)
    ((x, l) : (sl F j ⊗ L).obj Δ)).symm
  exact Or.comm

lemma box_hwe_left {F : KJ J ⥤ Type} {L : SSet.{0}} (S : Subfunctor F) (M : L.Subcomplex)
    (hS : ∀ j, IsDR (slSub S j)) (j : J) : hwe (slSub (boxS S (pbSub M)) j).ι := by
  have := ((hS j).unionProd_left M).hwe
  rw [← slSub_boxS] at this
  exact this

lemma box_hwe_right {F : KJ J ⥤ Type} {L : SSet.{0}} (S : Subfunctor F) (M : L.Subcomplex)
    (hM : IsDR M) (j : J) : hwe (slSub (boxS S (pbSub M)) j).ι := by
  have := (hM.unionProd_right (slSub S j)).hwe
  rw [← slSub_boxS] at this
  exact this

lemma Ext.of_iso {K : Type} [SmallCategory K] {Z F F' : K ⥤ Type} (e : F' ≅ F)
    (S : Subfunctor F) (h : Ext Z F S) : Ext Z F' (S.preimage e.hom) := by
  intro u
  let w : S.toFunctor ⟶ Z := Subfunctor.lift (S.ι ≫ e.inv) (by
    rintro k _ ⟨x, rfl⟩
    change e.hom.app k (e.inv.app k x.1) ∈ S.obj k
    rw [show e.hom.app k (e.inv.app k x.1) = x.1 from papp_congr e.inv_hom_id k x.1]
    exact x.2) ≫ u
  obtain ⟨v, hv⟩ := h w
  refine ⟨e.hom ≫ v, ?_⟩
  ext k ⟨x, hx⟩
  refine (papp_congr hv k ⟨e.hom.app k x, hx⟩).trans ?_
  change u.app k _ = u.app k _
  congr 1
  exact Subtype.ext (papp_congr e.hom_inv_id k x)

lemma Ext.target_iso {K : Type} [SmallCategory K] {Z Z' F : K ⥤ Type} (e : Z ≅ Z')
    (S : Subfunctor F) (h : Ext Z F S) : Ext Z' F S := by
  intro u
  obtain ⟨v, hv⟩ := h (u ≫ e.inv)
  exact ⟨v ≫ e.hom, by rw [← Category.assoc, hv, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

def uncCur (F : KJ J ⥤ Type) : unc (cur F) ≅ F :=
  NatIso.ofComponents (fun k => Iso.refl _) (fun {k k'} f => by
    ext (x : F.obj k)
    have e : f = (Prod.mkHom (𝟙 k.1) f.2 : k ⟶ (k.1, k'.2)) ≫
        (Prod.mkHom f.1 (𝟙 k'.2) : (k.1, k'.2) ⟶ k') := by ext <;> simp
    change F.map (Prod.mkHom f.1 (𝟙 k'.2) : (k.1, k'.2) ⟶ k')
      (F.map (Prod.mkHom (𝟙 k.1) f.2 : k ⟶ (k.1, k'.2)) x) = F.map f x
    conv_rhs => rw [e]
    rw [Functor.map_comp_apply])

end Bridge
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Enriched.FunctorCategory Limits

section Dict

variable {J : Type} [SmallCategory J]

noncomputable abbrev MapS (X Z : J ⥤ SSet.{0}) : SSet.{0} := SimplicialPresheaf.mappingSpace X Z

noncomputable abbrev preS {A B : J ⥤ SSet.{0}} (i : A ⟶ B) (Z : J ⥤ SSet.{0}) : MapS B Z ⟶ MapS A Z :=
  SimplicialPresheaf.mappingSpacePrecomp i Z

lemma preS_π {A B : J ⥤ SSet.{0}} (i : A ⟶ B) (Z : J ⥤ SSet.{0}) (j : J) :
    preS i Z ≫ enrichedHomπ SSet.{0} A Z j =
      enrichedHomπ SSet.{0} B Z j ≫ eHomWhiskerRight SSet.{0} (i.app j) (Z.obj j) := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have h1 := app_congr (enrichedComp_π SSet.{0} A B Z j) Δ
    (((homEquiv SSet.{0} i).app Δ PUnit.unit, x) :
      (enrichedHom SSet.{0} A B ⊗ enrichedHom SSet.{0} B Z).obj Δ)
  have h2 : (end_.π (diagram SSet.{0} A B) j).app Δ ((homEquiv SSet.{0} i).app Δ PUnit.unit) =
      (eHomEquiv SSet.{0} (i.app j)).app Δ PUnit.unit :=
    app_congr (homEquiv_apply_π SSet.{0} i j) Δ PUnit.unit
  refine h1.trans ?_
  change (eComp SSet.{0} (A.obj j) (B.obj j) (Z.obj j)).app Δ
    ((end_.π (diagram SSet.{0} A B) j).app Δ ((homEquiv SSet.{0} i).app Δ PUnit.unit),
      (end_.π (diagram SSet.{0} B Z) j).app Δ x) = _
  rw [h2]
  rfl

variable {X Z : J ⥤ SSet.{0}} {L : SSet.{0}}

lemma wedge_apply (t : L ⟶ MapS X Z) {i j : J} (f : i ⟶ j) {Δ Δ' : SimplexCategoryᵒᵖ}
    (l : L.obj Δ) (θ : Δ ⟶ Δ') (x : (X.obj i).obj Δ') :
    (Z.map f).app Δ' ((((t ≫ enrichedHomπ SSet.{0} X Z i).app Δ l).app Δ' θ) x) =
      (((t ≫ enrichedHomπ SSet.{0} X Z j).app Δ l).app Δ' θ) ((X.map f).app Δ' x) := by
  have h := app_congr (congrArg (fun m => t ≫ m) (enrichedHom_condition SSet.{0} X Z f)) Δ l
  have h2 := congrArg (fun (m : ((X.obj i).functorHom (Z.obj j)).obj Δ) => (m.app Δ' θ) x) h
  exact h2

lemma nat_apply (t : L ⟶ MapS X Z) (j : J) {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ')
    (l : L.obj Δ) {Δ'' : SimplexCategoryᵒᵖ} (θ' : Δ' ⟶ Δ'') :
    ((t ≫ enrichedHomπ SSet.{0} X Z j).app Δ' (L.map θ l)).app Δ'' θ' =
      ((t ≫ enrichedHomπ SSet.{0} X Z j).app Δ l).app Δ'' (θ ≫ θ') := by
  have h := ConcreteCategory.congr_hom ((t ≫ enrichedHomπ SSet.{0} X Z j).naturality θ) l
  exact congrArg (fun (m : ((X.obj j).functorHom (Z.obj j)).obj Δ') => m.app Δ'' θ') h

lemma homObj_nat {A B : SSet.{0}} {Δ : SimplexCategoryᵒᵖ} (h : (A.functorHom B).obj Δ)
    {Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') (x : A.obj Δ) :
    (h.app Δ' θ) (A.map θ x) = B.map θ ((h.app Δ (𝟙 Δ)) x) := by
  have h1 : (h.app Δ' (𝟙 Δ ≫ θ)) (A.map θ x) = B.map θ ((h.app Δ (𝟙 Δ)) x) :=
    ConcreteCategory.congr_hom (h.naturality θ (𝟙 Δ)) x
  exact (congrArg (fun m => (h.app Δ' m) (A.map θ x)) (Category.id_comp θ)).symm.trans h1

noncomputable def Φ (t : L ⟶ MapS X Z) : prodF (unc X) (pb L) ⟶ unc Z where
  app k := TypeCat.ofHom fun p =>
    (((t ≫ enrichedHomπ SSet.{0} X Z k.1).app k.2 p.2).app k.2 (𝟙 k.2)) p.1
  naturality {k k'} f := by
    ext ⟨(x : (X.obj k.1).obj k.2), (l : L.obj k.2)⟩
    have e1 := congrArg (fun (m : (X.obj k'.1).obj k'.2 ⟶ (Z.obj k'.1).obj k'.2) =>
      m ((X.map f.1).app k'.2 ((X.obj k.1).map f.2 x))) (nat_apply t k'.1 f.2 l (𝟙 k'.2))
    have e2 := (wedge_apply t f.1 l (f.2 ≫ 𝟙 k'.2) ((X.obj k.1).map f.2 x)).symm
    have e3 := homObj_nat ((t ≫ enrichedHomπ SSet.{0} X Z k.1).app k.2 l) f.2 x
    rw [Category.comp_id] at e1 e2
    exact e1.trans (e2.trans (congrArg ((Z.map f.1).app k'.2) e3))

lemma Φ_apply (t : L ⟶ MapS X Z) (k : KJ J) (x : (unc X).obj k) (l : L.obj k.2) :
    (Φ t).app k ((x, l) : (prodF (unc X) (pb L)).obj k) =
      (((t ≫ enrichedHomπ SSet.{0} X Z k.1).app k.2 l).app k.2 (𝟙 k.2)) x := rfl

lemma ψ_natΔ (ψ : prodF (unc X) (pb L) ⟶ unc Z) (j : J) {Δ Δ' : SimplexCategoryᵒᵖ} (g : Δ ⟶ Δ')
    (x : (X.obj j).obj Δ) (l : L.obj Δ) :
    ψ.app (j, Δ') (((X.obj j).map g x, L.map g l) : (prodF (unc X) (pb L)).obj (j, Δ')) =
      (Z.obj j).map g (ψ.app (j, Δ) ((x, l) : (prodF (unc X) (pb L)).obj (j, Δ))) := by
  have h := ConcreteCategory.congr_hom (ψ.naturality (Prod.mkHom (𝟙 j) g : (j, Δ) ⟶ (j, Δ')))
    ((x, l) : (prodF (unc X) (pb L)).obj (j, Δ))
  have e1 : (X.map (𝟙 j)).app Δ' ((X.obj j).map g x) = (X.obj j).map g x := by
    rw [X.map_id]; rfl
  have e2 : ∀ z, (Z.map (𝟙 j)).app Δ' ((Z.obj j).map g z) = (Z.obj j).map g z := fun z => by
    rw [Z.map_id]; rfl
  change ψ.app (j, Δ') (((X.map (𝟙 j)).app Δ' ((X.obj j).map g x), L.map g l) :
    (prodF (unc X) (pb L)).obj (j, Δ')) = (Z.map (𝟙 j)).app Δ' ((Z.obj j).map g _) at h
  exact (congrArg (fun y => ψ.app (j, Δ') ((y, L.map g l) :
    (prodF (unc X) (pb L)).obj (j, Δ'))) e1).symm.trans (h.trans (e2 _))

lemma ψ_natJ (ψ : prodF (unc X) (pb L) ⟶ unc Z) {i j : J} (f : i ⟶ j) (Δ : SimplexCategoryᵒᵖ)
    (x : (X.obj i).obj Δ) (l : L.obj Δ) :
    ψ.app (j, Δ) (((X.map f).app Δ x, l) : (prodF (unc X) (pb L)).obj (j, Δ)) =
      (Z.map f).app Δ (ψ.app (i, Δ) ((x, l) : (prodF (unc X) (pb L)).obj (i, Δ))) := by
  have h := ConcreteCategory.congr_hom (ψ.naturality (Prod.mkHom f (𝟙 Δ) : (i, Δ) ⟶ (j, Δ)))
    ((x, l) : (prodF (unc X) (pb L)).obj (i, Δ))
  have e1 : (X.obj i).map (𝟙 Δ) x = x := by rw [(X.obj i).map_id]; rfl
  have e2 : ∀ z : (Z.obj i).obj Δ, (Z.obj i).map (𝟙 Δ) z = z := fun z => by
    rw [(Z.obj i).map_id]; rfl
  have e3 : L.map (𝟙 Δ) l = l := by rw [L.map_id]; rfl
  change ψ.app (j, Δ) (((X.map f).app Δ ((X.obj i).map (𝟙 Δ) x), L.map (𝟙 Δ) l) :
    (prodF (unc X) (pb L)).obj (j, Δ)) = (Z.map f).app Δ ((Z.obj i).map (𝟙 Δ) _) at h
  exact (congrArg₂ (fun y m => ψ.app (j, Δ) (((X.map f).app Δ y, m) :
    (prodF (unc X) (pb L)).obj (j, Δ))) e1 e3).symm.trans
      (h.trans (congrArg ((Z.map f).app Δ) (e2 _)))

noncomputable def Ψτ (ψ : prodF (unc X) (pb L) ⟶ unc Z) (j : J) :
    L ⟶ (X.obj j).functorHom (Z.obj j) where
  app Δ := TypeCat.ofHom fun l =>
    { app := fun Δ' θ => TypeCat.ofHom fun x =>
        ψ.app (j, Δ') ((x, L.map θ l) : (prodF (unc X) (pb L)).obj (j, Δ'))
      naturality := fun {Δ' Δ''} g θ => by
        ext x
        refine Eq.trans ?_ (ψ_natΔ ψ j g x (L.map θ l))
        change ψ.app (j, Δ'') (((X.obj j).map g x, L.map (θ ≫ g) l) :
          (prodF (unc X) (pb L)).obj (j, Δ'')) = _
        rw [Functor.map_comp_apply] }
  naturality Δ Δ' θ₀ := by
    ext l Δ'' θ x
    change ψ.app (j, Δ'') ((x, L.map θ (L.map θ₀ l)) : (prodF (unc X) (pb L)).obj (j, Δ'')) =
      ψ.app (j, Δ'') ((x, L.map (θ₀ ≫ θ) l) : (prodF (unc X) (pb L)).obj (j, Δ''))
    rw [Functor.map_comp_apply]

noncomputable def Ψ (ψ : prodF (unc X) (pb L) ⟶ unc Z) : L ⟶ MapS X Z :=
  end_.lift (Ψτ ψ) (fun i j f => by
    refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun l => ?_)
    refine Functor.functorHom_ext (F := X.obj i) (G := Z.obj j) (fun Δ' θ => ?_)
    ext x
    exact (ψ_natJ ψ f Δ' x (L.map θ l)).symm)

lemma Ψ_π (ψ : prodF (unc X) (pb L) ⟶ unc Z) (j : J) :
    Ψ ψ ≫ enrichedHomπ SSet.{0} X Z j = Ψτ ψ j := end_.lift_π _ _ _

lemma Φ_Ψ (ψ : prodF (unc X) (pb L) ⟶ unc Z) : Φ (Ψ ψ) = ψ := by
  ext k ⟨(x : (X.obj k.1).obj k.2), (l : L.obj k.2)⟩
  have e1 := congrArg (fun (m : L ⟶ (X.obj k.1).functorHom (Z.obj k.1)) =>
    ((m.app k.2 l).app k.2 (𝟙 k.2)) x) (Ψ_π ψ k.1)
  have e2 : L.map (𝟙 k.2) l = l := by rw [L.map_id]; rfl
  exact e1.trans (congrArg (fun m => ψ.app (k.1, k.2)
    ((x, m) : (prodF (unc X) (pb L)).obj (k.1, k.2))) e2)

lemma Φ_inj {t t' : L ⟶ MapS X Z} (h : Φ t = Φ t') : t = t' := by
  refine end_.hom_ext fun j => ?_
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun l => ?_)
  refine Functor.functorHom_ext (F := X.obj j) (G := Z.obj j) (fun Δ' θ => ?_)
  ext x
  have key : ∀ s : L ⟶ MapS X Z, (((s ≫ enrichedHomπ SSet.{0} X Z j).app Δ l).app Δ' θ) x =
      (Φ s).app (j, Δ') ((x, L.map θ l) : (prodF (unc X) (pb L)).obj (j, Δ')) := fun s =>
    (congrArg (fun m => (((s ≫ enrichedHomπ SSet.{0} X Z j).app Δ l).app Δ' m) x)
      (Category.comp_id θ)).symm.trans
      (congrArg (fun (m : (X.obj j).obj Δ' ⟶ (Z.obj j).obj Δ') => m x)
        (nat_apply s j θ l (𝟙 Δ')).symm)
  exact (key t).trans ((congrArg (fun (m : prodF (unc X) (pb L) ⟶ unc Z) => m.app (j, Δ')
    ((x, L.map θ l) : (prodF (unc X) (pb L)).obj (j, Δ'))) h).trans (key t').symm)

lemma Φ_precomp {A B : J ⥤ SSet.{0}} (i : A ⟶ B) (t : L ⟶ MapS B Z) :
    Φ (t ≫ preS i Z) = prodMap (uncMap i) (pb L) ≫ Φ t := by
  ext k ⟨(x : (A.obj k.1).obj k.2), (l : L.obj k.2)⟩
  have e := congrArg (fun (m : L ⟶ (A.obj k.1).functorHom (Z.obj k.1)) =>
    ((m.app k.2 l).app k.2 (𝟙 k.2)) x)
    (show (t ≫ preS i Z) ≫ enrichedHomπ SSet.{0} A Z k.1 =
      (t ≫ enrichedHomπ SSet.{0} B Z k.1) ≫ eHomWhiskerRight SSet.{0} (i.app k.1) (Z.obj k.1) by
      rw [Category.assoc, preS_π, Category.assoc])
  exact e

def prodMapR {K : Type} [SmallCategory K] (F : K ⥤ Type) {P P' : K ⥤ Type} (ν : P ⟶ P') :
    prodF F P ⟶ prodF F P' where
  app k := TypeCat.ofHom fun x => (x.1, ν.app k x.2)
  naturality k k' f := by
    ext x
    refine Prod.ext ?_ ?_
    · rfl
    · exact ConcreteCategory.congr_hom (ν.naturality f) x.2

def pbMap {L L' : SSet.{0}} (m : L' ⟶ L) : pb (J := J) L' ⟶ pb L where
  app k := m.app k.2
  naturality _ _ f := m.naturality f.2

lemma Φ_whisker {L' : SSet.{0}} (m : L' ⟶ L) (t : L ⟶ MapS X Z) :
    Φ (m ≫ t) = prodMapR (unc X) (pbMap m) ≫ Φ t := rfl

end Dict
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Enriched.FunctorCategory Limits

section Dict2

variable {J : Type} [SmallCategory J] {Z : J ⥤ SSet.{0}} {L : SSet.{0}}

open Classical in
lemma lift_of_ext {A B : J ⥤ SSet.{0}} (i : A ⟶ B)
    (hinj : ∀ k, Function.Injective ((uncMap i).app k)) (M : L.Subcomplex)
    (hE : Ext (unc Z) (prodF (unc B) (pb L)) (boxS (Subfunctor.range (uncMap i)) (pbSub M))) :
    HasLiftingProperty M.ι (preS i Z) := by
  constructor
  intro t b sq
  have cons : ∀ (k : KJ J) (x : (unc A).obj k) (l : L.obj k.2) (hl : l ∈ M.obj k.2),
      (Φ t).app k (((uncMap i).app k x, ⟨l, hl⟩) : (prodF (unc B) (pb (M : SSet.{0}))).obj k) =
      (Φ b).app k ((x, l) : (prodF (unc A) (pb L)).obj k) := by
    intro k x l hl
    have h := congrArg Φ sq.w
    rw [Φ_precomp, Φ_whisker] at h
    exact papp_congr h k ((x, ⟨l, hl⟩) : (prodF (unc A) (pb (M : SSet.{0}))).obj k)
  let φ : ∀ k (p : (prodF (unc B) (pb L)).obj k),
      p ∈ (boxS (Subfunctor.range (uncMap i)) (pbSub M)).obj k → (unc Z).obj k := fun k p h =>
    if hl : p.2 ∈ M.obj k.2 then
      (Φ t).app k ((p.1, ⟨p.2, hl⟩) : (prodF (unc B) (pb (M : SSet.{0}))).obj k)
    else (Φ b).app k (((h.resolve_right hl).choose, p.2) : (prodF (unc A) (pb L)).obj k)
  have φpos : ∀ k p h (hl : p.2 ∈ M.obj k.2), φ k p h =
      (Φ t).app k ((p.1, ⟨p.2, hl⟩) : (prodF (unc B) (pb (M : SSet.{0}))).obj k) :=
    fun k p h hl => dif_pos hl
  have φx : ∀ k (x : (unc A).obj k) (l : L.obj k.2) h,
      φ k (((uncMap i).app k x, l) : (prodF (unc B) (pb L)).obj k) h =
      (Φ b).app k ((x, l) : (prodF (unc A) (pb L)).obj k) := by
    intro k x l h
    by_cases hl : l ∈ M.obj k.2
    · exact (φpos k _ h hl).trans (cons k x l hl)
    · have e1 : φ k (((uncMap i).app k x, l) : (prodF (unc B) (pb L)).obj k) h = (Φ b).app k
          (((h.resolve_right hl).choose, l) : (prodF (unc A) (pb L)).obj k) := dif_neg hl
      rw [e1, hinj k (h.resolve_right hl).choose_spec]
  have φcongr : ∀ k (p p' : (prodF (unc B) (pb L)).obj k) h h', p = p' → φ k p h = φ k p' h' := by
    intro k p p' h h' e
    subst e
    rfl
  obtain ⟨v, hv⟩ := hE (mkHom _ φ (by
    intro k k' f p h
    have h' : (prodF (unc B) (pb L)).map f p ∈
        (boxS (Subfunctor.range (uncMap i)) (pbSub M)).obj k' :=
      (boxS (Subfunctor.range (uncMap i)) (pbSub M)).map f h
    by_cases hl : p.2 ∈ M.obj k.2
    · have hl' : ((prodF (unc B) (pb L)).map f p).2 ∈ M.obj k'.2 := M.map f.2 hl
      rw [φpos k p h hl, φpos k' _ h' hl']
      exact ConcreteCategory.congr_hom ((Φ t).naturality f)
        ((p.1, ⟨p.2, hl⟩) : (prodF (unc B) (pb (M : SSet.{0}))).obj k)
    · obtain ⟨x, hx⟩ := h.resolve_right hl
      obtain ⟨y, l⟩ := p
      simp only at hx
      subst hx
      have e : (prodF (unc B) (pb L)).map f
          (((uncMap i).app k x, l) : (prodF (unc B) (pb L)).obj k) =
          (((uncMap i).app k' ((unc A).map f x), L.map f.2 l) :
            (prodF (unc B) (pb L)).obj k') := by
        refine Prod.ext ?_ rfl
        exact (ConcreteCategory.congr_hom ((uncMap i).naturality f) x).symm
      rw [φx k x l h, φcongr k' _ _ h' (e ▸ h') e,
        φx k' ((unc A).map f x) (L.map f.2 l) (e ▸ h')]
      exact ConcreteCategory.congr_hom ((Φ b).naturality f)
        ((x, l) : (prodF (unc A) (pb L)).obj k)))
  refine ⟨⟨{ l := Ψ v, fac_left := Φ_inj ?_, fac_right := Φ_inj ?_ }⟩⟩
  · rw [Φ_whisker, Φ_Ψ]
    ext k ⟨y, ⟨l, hl⟩⟩
    exact (papp_congr hv k ⟨(y, l), Or.inr hl⟩).trans
      (φpos k ((y, l) : (prodF (unc B) (pb L)).obj k) (Or.inr hl) hl)
  · rw [Φ_precomp, Φ_Ψ]
    ext k ⟨x, l⟩
    exact (papp_congr hv k ⟨((uncMap i).app k x, l), Or.inl ⟨x, rfl⟩⟩).trans
      (φx k x l (Or.inl ⟨x, rfl⟩))

lemma ext_of_lift {A B : J ⥤ SSet.{0}} (i : A ⟶ B) (M : L.Subcomplex)
    (h : HasLiftingProperty M.ι (preS i Z)) :
    Ext (unc Z) (prodF (unc B) (pb L)) (boxS (Subfunctor.range (uncMap i)) (pbSub M)) := by
  intro u
  let u₁ : prodF (unc B) (pb (M : SSet.{0})) ⟶ unc Z :=
    Subfunctor.lift (prodMapR (unc B) (pbMap M.ι)) (by
      rintro k _ ⟨p, rfl⟩
      exact Or.inr p.2.2) ≫ u
  let u₂ : prodF (unc A) (pb L) ⟶ unc Z :=
    Subfunctor.lift (prodMap (uncMap i) (pb L)) (by
      rintro k _ ⟨p, rfl⟩
      exact Or.inl ⟨p.1, rfl⟩) ≫ u
  have sq : CommSq (Ψ u₁) M.ι (preS i Z) (Ψ u₂) := ⟨Φ_inj (by
    rw [Φ_precomp, Φ_whisker, Φ_Ψ, Φ_Ψ]
    rfl)⟩
  have e1 : prodMapR (unc B) (pbMap M.ι) ≫ Φ sq.lift = u₁ := by
    rw [← Φ_whisker, sq.fac_left, Φ_Ψ]
  have e2 : prodMap (uncMap i) (pb L) ≫ Φ sq.lift = u₂ := by
    rw [← Φ_precomp, sq.fac_right, Φ_Ψ]
  refine ⟨Φ sq.lift, ?_⟩
  ext k ⟨⟨y, m⟩, hm⟩
  rcases hm with ⟨x, hx⟩ | hm
  · simp only at hx
    subst hx
    exact papp_congr e2 k ((x, m) : (prodF (unc A) (pb L)).obj k)
  · exact papp_congr e1 k ((y, ⟨m, hm⟩) : (prodF (unc B) (pb (M : SSet.{0}))).obj k)

end Dict2
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Enriched.FunctorCategory Limits

section Dict3

variable {J : Type} [SmallCategory J]

open modelCategoryQuillen HomotopicalAlgebra in
lemma kan_of_ext {X Z : J ⥤ SSet.{0}}
    (hE : ∀ (n : ℕ) (k : Fin (n + 2)), Ext (unc Z) (prodF (unc X) (pb Δ[n + 1]))
      (boxS ⊥ (pbSub (horn.{0} (n + 1) k)))) : KanComplex (MapS X Z) := by
  have key : ∀ (n : ℕ) (k : Fin (n + 2)), HasLiftingProperty (horn.{0} (n + 1) k).ι
      (terminal.from (MapS X Z)) := by
    intro n k
    constructor
    intro t b sq
    let Λ : (Δ[n + 1] : SSet.{0}).Subcomplex := horn.{0} (n + 1) k
    let φ : ∀ k' (p : (prodF (unc X) (pb Δ[n + 1])).obj k'),
        p ∈ (boxS (⊥ : Subfunctor (unc X)) (pbSub Λ)).obj k' → (unc Z).obj k' := fun k' p h =>
      (Φ t).app k' ((p.1, ⟨p.2, h.resolve_left (fun h' => h')⟩) :
        (prodF (unc X) (pb (Λ : SSet.{0}))).obj k')
    obtain ⟨v, hv⟩ := hE n k (mkHom _ φ (fun {k' k''} f p h =>
      ConcreteCategory.congr_hom ((Φ t).naturality f)
        ((p.1, ⟨p.2, h.resolve_left (fun h' => h')⟩) :
          (prodF (unc X) (pb (Λ : SSet.{0}))).obj k')))
    refine ⟨⟨{ l := Ψ v, fac_left := Φ_inj ?_, fac_right := terminal.hom_ext _ _ }⟩⟩
    rw [Φ_whisker, Φ_Ψ]
    ext k' ⟨y, ⟨l, hl⟩⟩
    exact papp_congr hv k' ⟨(y, l), Or.inr hl⟩
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨k⟩⟩ := hf
  exact key n k

def ofUnc {X Z : J ⥤ SSet.{0}} (ψ : unc X ⟶ unc Z) : X ⟶ Z := toCur (𝟙 (unc X)) ≫ ofCur ψ

lemma uncMap_ofUnc {X Z : J ⥤ SSet.{0}} (ψ : unc X ⟶ unc Z) : uncMap (ofUnc ψ) = ψ := rfl

lemma uncMap_inj {X Z : J ⥤ SSet.{0}} {f g : X ⟶ Z} (h : uncMap f = uncMap g) : f = g := by
  ext j Δ x
  exact papp_congr h (j, Δ) x

lemma uncMap_comp {X Y Z : J ⥤ SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    uncMap (f ≫ g) = uncMap f ≫ uncMap g := rfl

lemma surj_pts {X Y : SSet.{0}} (f : X ⟶ Y) [KanComplex X] [KanComplex Y] (hf : hwe f)
    (hl : HasLiftingProperty (vtx 0).ι f) (y : 𝟙_ SSet.{0} ⟶ Y) :
    ∃ x : 𝟙_ SSet.{0} ⟶ X, x ≫ f = y := by
  rw [hwe_iff] at hf
  obtain ⟨g, hg⟩ := (hf X inferInstance).1 (𝟙 X)
  obtain ⟨H, h0, h1⟩ := (hf Y inferInstance).2 (g ≫ f) (𝟙 Y) (by simpa using hg.postcomp f)
  let P : Δ[1] ⟶ Y := (λ_ Δ[1]).inv ≫ y ▷ Δ[1] ≫ H
  have sq : CommSq (CartesianMonoidalCategory.toUnit _ ≫ y ≫ g) (vtx 0).ι f P := ⟨by
    ext Δ ⟨e, he⟩
    have e1 := app_congr (whisker_vtx0 Y) Δ
      ((y.app Δ PUnit.unit, ⟨e, he⟩) : (Y ⊗ ((vtx 0 : (Δ[1] : SSet.{0}).Subcomplex) :
        SSet.{0})).obj Δ)
    have e2 := app_congr h0 Δ (y.app Δ PUnit.unit)
    change f.app Δ (g.app Δ (y.app Δ PUnit.unit)) =
      H.app Δ ((y.app Δ PUnit.unit, e) : (Y ⊗ Δ[1]).obj Δ)
    exact e2.symm.trans (congrArg (H.app Δ) e1.symm)⟩
  refine ⟨(ι₁ ≫ (λ_ Δ[1]).hom) ≫ sq.lift, ?_⟩
  rw [Category.assoc, sq.fac_right]
  change (ι₁ ≫ (λ_ Δ[1]).hom) ≫ (λ_ Δ[1]).inv ≫ y ▷ Δ[1] ≫ H = y
  rw [Category.assoc, Iso.hom_inv_id_assoc, ι₁_comp_assoc, h1, Category.comp_id]

end Dict3
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Enriched.FunctorCategory Limits

section Local

variable {J : Type} [SmallCategory J]

abbrev InjFib (Z : J ⥤ SSet.{0}) : Prop :=
  SimplicialPresheaf.injectiveFibrations J (terminal.from Z)

lemma kan_mapS {X Z : J ⥤ SSet.{0}} (hZ : InjFib Z) : KanComplex (MapS X Z) :=
  kan_of_ext fun _ k => bridge _ hZ (box_hwe_right _ _ (horn_isDR k))

lemma inj_of_cof {A B : J ⥤ SSet.{0}} (i : A ⟶ B)
    (h : SimplicialPresheaf.injectiveCofibrations J i) (k : KJ J) :
    Function.Injective ((uncMap i).app k) := by
  have h1 : Mono (i.app k.1) := h k.1
  have h2 : Mono ((i.app k.1).app k.2) := (NatTrans.mono_iff_mono_app _).1 h1 k.2
  exact (mono_iff_injective _).1 h2

def prodFst {K : Type} [SmallCategory K] (F P : K ⥤ Type) : prodF F P ⟶ F where
  app k := TypeCat.ofHom fun x => x.1

def prodSec (F : KJ J ⥤ Type) : F ⟶ prodF F (pb (𝟙_ SSet.{0})) where
  app k := TypeCat.ofHom fun x => (x, PUnit.unit)

theorem fib_of_local {S : MorphismProperty (J ⥤ SSet.{0})} {Z : J ⥤ SSet.{0}}
    (hZ : SimplicialPresheaf.IsLocal S Z) :
    SimplicialPresheaf.localFibrations S (terminal.from Z) := by
  intro A B i hi
  obtain ⟨hcof, hw⟩ := hi
  constructor
  intro u b sq
  have hinj := inj_of_cof i hcof
  have hf : hwe (preS i Z) := hw Z hZ
  have : KanComplex (MapS B Z) := kan_mapS hZ.1
  have : KanComplex (MapS A Z) := kan_mapS hZ.1
  have hl : HasLiftingProperty (vtx 0).ι (preS i Z) :=
    lift_of_ext i hinj (vtx 0) (bridge _ hZ.1 (box_hwe_right _ _ vtx0_isDR))
  obtain ⟨x, hx⟩ := surj_pts (preS i Z) hf hl (Ψ (prodFst _ _ ≫ uncMap u))
  refine ⟨⟨⟨ofUnc (prodSec _ ≫ Φ x), uncMap_inj ?_, terminal.hom_ext _ _⟩⟩⟩
  have h1 := congrArg Φ hx
  rw [Φ_precomp, Φ_Ψ] at h1
  rw [uncMap_comp, uncMap_ofUnc]
  have h2 := congrArg (fun m => prodSec (unc A) ≫ m) h1
  exact h2

end Local
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Cofree

variable {J : Type} [SmallCategory J]

lemma mkHom_comp_eq {j j' : J} {Δ Δ' : SimplexCategoryᵒᵖ} (g : j ⟶ j') (θ : Δ ⟶ Δ') :
    (Prod.mkHom g (𝟙 Δ) : ((j, Δ) : KJ J) ⟶ (j', Δ)) ≫ Prod.mkHom (𝟙 j') θ =
      (Prod.mkHom (𝟙 j) θ : ((j, Δ) : KJ J) ⟶ (j, Δ')) ≫ Prod.mkHom g (𝟙 Δ') := by
  ext <;> simp

def cofree (j : J) (K : SSet.{0}) : KJ J ⥤ Type where
  obj k := (k.1 ⟶ j) → K.obj k.2
  map f := TypeCat.ofHom fun w g => K.map f.2 (w (f.1 ≫ g))
  map_id k := by
    ext w g
    simp
  map_comp f g := by
    ext w h
    simp

lemma ext_cofree {F : KJ J ⥤ Type} (T : Subfunctor F) (j : J) (K : SSet.{0})
    (h : ∀ a : ((slSub T j : (sl F j).Subcomplex) : SSet.{0}) ⟶ K,
      ∃ l : sl F j ⟶ K, (slSub T j).ι ≫ l = a) : Ext (cofree j K) F T := by
  intro u
  have hu : ∀ {k k' : KJ J} (f : k ⟶ k') (x : T.toFunctor.obj k) (g : k'.1 ⟶ j),
      u.app k' (T.toFunctor.map f x) g = K.map f.2 (u.app k x (f.1 ≫ g)) := fun f x g =>
    congrFun (ConcreteCategory.congr_hom (u.naturality f) x) g
  obtain ⟨l, hl⟩ := h
    { app := fun Δ => TypeCat.ofHom fun x => u.app (j, Δ) x (𝟙 j)
      naturality := fun Δ Δ' θ => by
        ext x
        have := hu (Prod.mkHom (𝟙 j) θ : ((j, Δ) : KJ J) ⟶ (j, Δ')) x (𝟙 j)
        rw [Category.id_comp] at this
        exact this }
  have hl' : ∀ (Δ : SimplexCategoryᵒᵖ) (x : F.obj (j, Δ)) (hx : x ∈ T.obj (j, Δ)),
      l.app Δ x = u.app (j, Δ) ⟨x, hx⟩ (𝟙 j) := fun Δ x hx => app_congr hl Δ ⟨x, hx⟩
  refine ⟨{ app := fun k => TypeCat.ofHom fun x g =>
              l.app k.2 (F.map (Prod.mkHom g (𝟙 k.2) : k ⟶ (j, k.2)) x)
            naturality := fun {k k'} f => by
              ext x
              funext g
              have n1 : l.app k'.2 (F.map (Prod.mkHom (𝟙 j) f.2 : ((j, k.2) : KJ J) ⟶ (j, k'.2))
                  (F.map (Prod.mkHom (f.1 ≫ g) (𝟙 k.2) : k ⟶ (j, k.2)) x)) =
                  K.map f.2 (l.app k.2 (F.map (Prod.mkHom (f.1 ≫ g) (𝟙 k.2) : k ⟶ (j, k.2)) x)) :=
                ConcreteCategory.congr_hom (l.naturality f.2) _
              refine Eq.trans ?_ n1
              change l.app k'.2 (F.map _ (F.map f x)) = _
              rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
              congr 2
              ext
              simp }, ?_⟩
  ext k ⟨x, hx⟩
  funext g
  refine (hl' k.2 _ (T.map (Prod.mkHom g (𝟙 k.2) : k ⟶ (j, k.2)) hx)).trans ?_
  have := hu (Prod.mkHom g (𝟙 k.2) : k ⟶ (j, k.2)) ⟨x, hx⟩ (𝟙 j)
  refine this.trans ?_
  change K.map (𝟙 k.2) (u.app k ⟨x, hx⟩ (g ≫ 𝟙 j)) = _
  rw [Category.comp_id, K.map_id]
  rfl

lemma sl_ext_of_cofree {F : KJ J ⥤ Type} (T : Subfunctor F) (j : J) (K : SSet.{0})
    (h : Ext (cofree j K) F T)
    (a : ((slSub T j : (sl F j).Subcomplex) : SSet.{0}) ⟶ K) :
    ∃ l : sl F j ⟶ K, (slSub T j).ι ≫ l = a := by
  obtain ⟨ψ, hψ⟩ := h (mkHom T (fun k x hx g => a.app k.2
      ⟨F.map (Prod.mkHom g (𝟙 k.2) : k ⟶ (j, k.2)) x, T.map _ hx⟩) (by
    intro k k' f x hx
    funext g
    have n1 := ConcreteCategory.congr_hom (a.naturality f.2)
      ⟨F.map (Prod.mkHom (f.1 ≫ g) (𝟙 k.2) : k ⟶ (j, k.2)) x, T.map _ hx⟩
    refine Eq.trans ?_ n1
    change a.app k'.2 _ = a.app k'.2 _
    congr 1
    apply Subtype.ext
    change F.map _ (F.map f x) = F.map _ (F.map _ x)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    congr 2
    ext
    simp))
  have hψ' : ∀ (k : KJ J) (x : F.obj k) (hx : x ∈ T.obj k) (g : k.1 ⟶ j),
      ψ.app k x g = a.app k.2 ⟨F.map (Prod.mkHom g (𝟙 k.2) : k ⟶ (j, k.2)) x, T.map _ hx⟩ :=
    fun k x hx g => congrFun (papp_congr hψ k ⟨x, hx⟩) g
  have hn : ∀ {k k' : KJ J} (f : k ⟶ k') (x : F.obj k) (g : k'.1 ⟶ j),
      ψ.app k' (F.map f x) g = K.map f.2 (ψ.app k x (f.1 ≫ g)) := fun f x g =>
    congrFun (ConcreteCategory.congr_hom (ψ.naturality f) x) g
  refine ⟨{ app := fun Δ => TypeCat.ofHom fun x => ψ.app (j, Δ) x (𝟙 j)
            naturality := fun Δ Δ' θ => by
              ext x
              have := hn (Prod.mkHom (𝟙 j) θ : ((j, Δ) : KJ J) ⟶ (j, Δ')) x (𝟙 j)
              rw [Category.id_comp] at this
              exact this }, ?_⟩
  ext Δ ⟨x, hx⟩
  refine (hψ' (j, Δ) x hx (𝟙 j)).trans ?_
  change a.app Δ _ = a.app Δ _
  congr 1
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (F.map_id (j, Δ)) x

end Cofree
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section HweExt

variable {X : SSet.{0}}

lemma hwe_of_ext (A : X.Subcomplex)
    (h0 : ∀ (K : SSet.{0}), KanComplex K → ∀ a : (A : SSet.{0}) ⟶ K, ∃ l : X ⟶ K, A.ι ≫ l = a)
    (h1 : ∀ (K : SSet.{0}), KanComplex K → ∀ w : ((A.unionProd (∂Δ[1] : (Δ[1] :
      SSet.{0}).Subcomplex) : (X ⊗ Δ[1]).Subcomplex) : SSet.{0}) ⟶ K,
      ∃ G : X ⊗ Δ[1] ⟶ K, (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex)).ι ≫ G = w) :
    hwe A.ι := by
  rw [hwe_iff]
  intro K hK
  refine ⟨fun g => ?_, fun h h' hh => ?_⟩
  · obtain ⟨l, hl⟩ := h0 K hK g
    exact ⟨l, Htpy.of_eq hl⟩
  · obtain ⟨H, hH0, hH1⟩ := hh
    let bd : (Δ[1] : SSet.{0}).Subcomplex := ∂Δ[1]
    have po := Subcomplex.unionProd.isPushout A bd
    let toBd : X ⊗ (bd : SSet.{0}) ⟶ (bdQ X : SSet.{0}) := Subcomplex.lift (X ◁ bd.ι) (by
      rintro Δ _ ⟨p, rfl⟩
      exact p.2.2)
    let w₁ : X ⊗ (bd : SSet.{0}) ⟶ K := toBd ≫ (ρ_ _).inv ≫ bdCase (T := 𝟙_ SSet.{0})
      (CartesianMonoidalCategory.fst _ _ ≫ h) (CartesianMonoidalCategory.fst _ _ ≫ h')
    have hw₁ : ∀ (Δ : SimplexCategoryᵒᵖ) (x : X.obj Δ),
        (∀ hm, w₁.app Δ ((x, ⟨(ι₀.app Δ x).2, hm⟩) : (X ⊗ (bd : SSet.{0})).obj Δ) = h.app Δ x) ∧
        (∀ hm, w₁.app Δ ((x, ⟨(ι₁.app Δ x).2, hm⟩) : (X ⊗ (bd : SSet.{0})).obj Δ) = h'.app Δ x) :=
      fun Δ x => ⟨fun hm => bdCase_pos _ _ x _ _, fun hm => bdCase_neg _ _ x _ _⟩
    obtain ⟨G, hG⟩ := h1 K hK (po.desc w₁ H (by
      ext Δ ⟨⟨x, hx⟩, ⟨e, he⟩⟩
      rcases bd_cases x e he with h2 | h2
      · subst h2
        exact ((hw₁ Δ x).1 _).trans (app_congr hH0 Δ ⟨x, hx⟩).symm
      · subst h2
        exact ((hw₁ Δ x).2 _).trans (app_congr hH1 Δ ⟨x, hx⟩).symm))
    have hG' : ∀ (Δ : SimplexCategoryᵒᵖ) (x : X.obj Δ) (e : (Δ[1] : SSet.{0}).obj Δ)
        (he : e ∈ bd.obj Δ), G.app Δ ((x, e) : (X ⊗ Δ[1]).obj Δ) =
        w₁.app Δ ((x, ⟨e, he⟩) : (X ⊗ (bd : SSet.{0})).obj Δ) := fun Δ x e he => by
      have h2 := app_congr (congrArg (fun m => Subcomplex.unionProd.ι₁ A bd ≫ m) hG) Δ
        ((x, ⟨e, he⟩) : (X ⊗ (bd : SSet.{0})).obj Δ)
      refine Eq.trans ?_ (h2.trans ?_)
      · rfl
      · exact app_congr (po.inl_desc _ _ _) Δ _
    refine ⟨G, ?_, ?_⟩
    · ext Δ x
      exact (hG' Δ x _ (c0_mem x)).trans ((hw₁ Δ x).1 _)
    · ext Δ x
      exact (hG' Δ x _ (c1_mem x)).trans ((hw₁ Δ x).2 _)

end HweExt
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Good

variable {J : Type} [SmallCategory J]

def prodUnitIso (F : KJ J ⥤ Type) : prodF F (pb (𝟙_ SSet.{0})) ≅ F where
  hom := prodFst _ _
  inv := prodSec F
  hom_inv_id := by
    ext k ⟨x, u⟩
    rfl
  inv_hom_id := rfl

lemma zLLP₀ {G : Gen (KJ J)} {Y Z : KJ J ⥤ Type} (hG : ∀ a, Ext Z (G.C a) (G.D a)) :
    Ext Z (RObj G Y) (Subfunctor.range (Rη G Y)) := by
  have h1 : ∀ a, Ext Z (prodF (G.C a) (pb (𝟙_ SSet.{0})))
      (boxS (G.D a) (pbSub (⊥ : (𝟙_ SSet.{0}).Subcomplex))) := fun a => by
    have h := Ext.of_iso (prodUnitIso (G.C a)) (G.D a) (hG a)
    have e : boxS (G.D a) (pbSub (⊥ : (𝟙_ SSet.{0}).Subcomplex)) =
        (G.D a).preimage (prodUnitIso (G.C a)).hom := by
      ext k ⟨x, u⟩
      exact ⟨fun h => h.resolve_right (fun h' => h'), Or.inl⟩
    rw [e]
    exact h
  have h2 := zLLP (Y := Y) (pbSub (⊥ : (𝟙_ SSet.{0}).Subcomplex)) h1
  have h3 := Ext.of_iso (prodUnitIso (RObj G Y)).symm _ h2
  have e : Subfunctor.range (Rη G Y) = (boxS (Subfunctor.range (Rη G Y))
      (pbSub (⊥ : (𝟙_ SSet.{0}).Subcomplex))).preimage (prodUnitIso (RObj G Y)).symm.hom := by
    ext k x
    exact ⟨fun h => Or.inl h, fun h => h.resolve_right (fun h' => h')⟩
  rw [e]
  exact h3

def GoodGen (G : Gen (KJ J)) : Prop := ∀ a j, IsDR (slSub (G.D a) j)

lemma good_cofree {G : Gen (KJ J)} (hg : GoodGen G) (j : J) (K : SSet.{0}) [KanComplex K]
    (a : G.ι) : Ext (cofree j K) (G.C a) (G.D a) :=
  ext_cofree _ j K (fun a' => (hg a j).ext hornFill a')

lemma good_cofree_box {G : Gen (KJ J)} (hg : GoodGen G) (j : J) (K : SSet.{0}) [KanComplex K]
    {L : SSet.{0}} (M : L.Subcomplex) (a : G.ι) :
    Ext (cofree j K) (prodF (G.C a) (pb L)) (boxS (G.D a) (pbSub M)) := by
  refine ext_cofree _ j K ?_
  have key : ∀ (Q : (sl (G.C a) j ⊗ L).Subcomplex), Q = (slSub (G.D a) j).unionProd M →
      ∀ a' : (Q : SSet.{0}) ⟶ K, ∃ l : sl (G.C a) j ⊗ L ⟶ K, Q.ι ≫ l = a' := by
    rintro Q rfl a'
    exact ((hg a j).unionProd_left M).ext hornFill a'
  exact key _ (slSub_boxS _ _ j)

noncomputable def ηC (G : Gen (KJ J)) (X : J ⥤ SSet.{0}) : X ⟶ cur (RObj G (unc X)) :=
  toCur (Rη G (unc X))

lemma η_hwe {G : Gen (KJ J)} (hg : GoodGen G) (X : J ⥤ SSet.{0}) (j : J) :
    hwe ((ηC G X).app j) := by
  let A : (sl (RObj G (unc X)) j).Subcomplex := slSub (Subfunctor.range (Rη G (unc X))) j
  have hA : hwe A.ι := by
    refine hwe_of_ext A (fun K hK a => ?_) (fun K hK w => ?_)
    · exact sl_ext_of_cofree _ j K (zLLP₀ (good_cofree hg j K)) a
    · have key : ∀ (Q : (sl (RObj G (unc X)) j ⊗ Δ[1]).Subcomplex),
          Q = slSub (boxS (Subfunctor.range (Rη G (unc X)))
            (pbSub (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex))) j →
          ∀ w : (Q : SSet.{0}) ⟶ K, ∃ l : sl (RObj G (unc X)) j ⊗ Δ[1] ⟶ K, Q.ι ≫ l = w := by
        rintro Q rfl w
        exact sl_ext_of_cofree _ j K (zLLP _ (good_cofree_box hg j K _)) w
      exact key _ (slSub_boxS _ _ j).symm w
  let θ : X.obj j ⟶ (A : SSet.{0}) := Subcomplex.lift ((ηC G X).app j) (by
    rintro Δ _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩)
  have : ∀ Δ, IsIso (θ.app Δ) := fun Δ => (isIso_iff_bijective _).2 ⟨fun x y h => by
    have h1 : NF.inl (G := G) (Y := unc X) (k := (j, Δ)) x =
        NF.inl (G := G) (Y := unc X) (k := (j, Δ)) y :=
      congrArg (fun t : (A : SSet.{0}).obj Δ => t.1.1) h
    injection h1, fun ⟨t, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩⟩
  have : IsIso θ := NatIso.isIso_of_isIso_app θ
  have hθ : hwe θ := hwe_of_he θ (inv θ) (Or.inl (Htpy.of_eq (IsIso.hom_inv_id θ)))
    (Or.inl (Htpy.of_eq (IsIso.inv_hom_id θ)))
  exact hwe_comp hθ hA

end Good
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Alpha1

variable {K : Type} [SmallCategory K] {Z F F' : K ⥤ Type}

lemma ext_mono (φ : F' ⟶ F) (hφ : ∀ k, Function.Injective (φ.app k))
    (h : Ext Z F (Subfunctor.range φ)) (u : F' ⟶ Z) : ∃ v : F ⟶ Z, φ ≫ v = u := by
  obtain ⟨v, hv⟩ := h (mkHom _ (fun k _ hx => u.app k hx.choose) (by
    intro k k' f x hx
    have h1 := hx.choose_spec
    have h2 := ((Subfunctor.range φ).map f hx).choose_spec
    have e : ((Subfunctor.range φ).map f hx).choose = F'.map f hx.choose :=
      hφ k' (h2.trans ((congrArg (F.map f) h1.symm).trans
        (ConcreteCategory.congr_hom (φ.naturality f) hx.choose).symm))
    rw [e]
    exact ConcreteCategory.congr_hom (u.naturality f) hx.choose))
  refine ⟨v, ?_⟩
  ext k y
  have hy : φ.app k y ∈ (Subfunctor.range φ).obj k := ⟨y, rfl⟩
  refine (papp_congr hv k ⟨φ.app k y, hy⟩).trans ?_
  exact congrArg (u.app k) (hφ k hy.choose_spec)

open Classical in
lemma glue2 (S T : Subfunctor F) (u : S.toFunctor ⟶ Z) (v : T.toFunctor ⟶ Z)
    (hc : ∀ k (x : F.obj k) (hs : x ∈ S.obj k) (ht : x ∈ T.obj k),
      u.app k ⟨x, hs⟩ = v.app k ⟨x, ht⟩) :
    ∃ w : (S ⊔ T).toFunctor ⟶ Z, Subfunctor.homOfLe le_sup_left ≫ w = u := by
  let φ : ∀ k (x : F.obj k), x ∈ (S ⊔ T).obj k → Z.obj k := fun k x hx =>
    if hs : x ∈ S.obj k then u.app k ⟨x, hs⟩ else v.app k ⟨x, hx.resolve_left hs⟩
  have φS : ∀ k x hx (hs : x ∈ S.obj k), φ k x hx = u.app k ⟨x, hs⟩ := fun k x hx hs => dif_pos hs
  have φT : ∀ k x hx (ht : x ∈ T.obj k), φ k x hx = v.app k ⟨x, ht⟩ := fun k x hx ht => by
    by_cases hs : x ∈ S.obj k
    · exact (φS k x hx hs).trans (hc k x hs ht)
    · exact dif_neg hs
  refine ⟨mkHom _ φ ?_, ?_⟩
  · intro k k' f x hx
    have hx' := (S ⊔ T).map f hx
    rcases hx with hs | ht
    · rw [φS k' _ hx' (S.map f hs), φS k x (Or.inl hs) hs]
      exact ConcreteCategory.congr_hom (u.naturality f) ⟨x, hs⟩
    · rw [φT k' _ hx' (T.map f ht), φT k x (Or.inr ht) ht]
      exact ConcreteCategory.congr_hom (v.naturality f) ⟨x, ht⟩
  · ext k ⟨x, hs⟩
    exact φS k x (Or.inl hs) hs

end Alpha1

section Alpha2

lemma IsDR.of_iso {X X' : SSet.{0}} (e : X ≅ X') (Q : X.Subcomplex) (Q' : X'.Subcomplex)
    (hQ : Q = Q'.preimage e.hom) (h : IsDR Q) : IsDR Q' := by
  subst hQ
  obtain ⟨H, hH, hp⟩ := h
  have he : ∀ Δ (x : X'.obj Δ), e.hom.app Δ (e.inv.app Δ x) = x := fun Δ x =>
    app_congr e.inv_hom_id Δ x
  refine ⟨e.inv ▷ Δ[1] ≫ H ≫ e.hom, ?_, ?_⟩
  · rcases hH with ⟨h0, hr⟩ | ⟨h1, hr⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rw [ι₀_comp_assoc, reassoc_of% h0, e.inv_hom_id]
      · rintro Δ _ ⟨x, rfl⟩
        exact hr Δ ⟨e.inv.app Δ x, rfl⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rw [ι₁_comp_assoc, reassoc_of% h1, e.inv_hom_id]
      · rintro Δ _ ⟨x, rfl⟩
        exact hr Δ ⟨e.inv.app Δ x, rfl⟩
  · rintro Δ ⟨x, t⟩ hx
    refine hp Δ ((e.inv.app Δ x, t) : (X ⊗ Δ[1]).obj Δ) ?_
    change e.hom.app Δ (e.inv.app Δ x) ∈ Q'.obj Δ
    rw [he]
    exact hx

open modelCategoryQuillen HomotopicalAlgebra in
lemma kan_of_iso {X Y : SSet.{0}} (e : Y ≅ X) [KanComplex X] : KanComplex Y :=
  isFibrant_of_fibration e.hom

variable {J : Type} [SmallCategory J]

def slIsoOf {F F' : KJ J ⥤ Type} (e : F ≅ F') (j : J) : sl F j ≅ sl F' j where
  hom := (curMap e.hom).app j
  inv := (curMap e.inv).app j
  hom_inv_id := by
    ext Δ x
    exact papp_congr e.hom_inv_id (j, Δ) x
  inv_hom_id := by
    ext Δ x
    exact papp_congr e.inv_hom_id (j, Δ) x

inductive Tm (k₀ : KJ J) : KJ J → Type
  | gen : Tm k₀ k₀
  | act {k k' : KJ J} (f : k ⟶ k') (t : Tm k₀ k) : Tm k₀ k'
  | htp (j : J) (Δ : SimplexCategoryᵒᵖ) (e : (Δ[1] : SSet.{0}).obj Δ) (t : Tm k₀ (j, Δ)) :
      Tm k₀ (j, Δ)

def Tm.eval (F : KJ J ⥤ Type) (H : ∀ j, sl F j ⊗ Δ[1] ⟶ sl F j) {k₀ : KJ J} (x₀ : F.obj k₀) :
    ∀ {k : KJ J}, Tm k₀ k → F.obj k
  | _, .gen => x₀
  | _, .act f t => F.map f (Tm.eval F H x₀ t)
  | _, .htp j Δ e t => (H j).app Δ ((Tm.eval F H x₀ t, e) : (sl F j ⊗ Δ[1]).obj Δ)

def genSub (F : KJ J ⥤ Type) (H : ∀ j, sl F j ⊗ Δ[1] ⟶ sl F j) {k₀ : KJ J} (x₀ : F.obj k₀) :
    Subfunctor F where
  obj k := Set.range (Tm.eval F H x₀ (k := k))
  map f := by
    rintro _ ⟨t, rfl⟩
    exact ⟨.act f t, rfl⟩

def HClosed {F : KJ J ⥤ Type} (H : ∀ j, sl F j ⊗ Δ[1] ⟶ sl F j) (T : Subfunctor F) : Prop :=
  ∀ (j : J) (Δ : SimplexCategoryᵒᵖ) (p : (sl F j ⊗ Δ[1]).obj Δ),
    p.1 ∈ T.obj (j, Δ) → (H j).app Δ p ∈ T.obj (j, Δ)

lemma genSub_closed (F : KJ J ⥤ Type) (H : ∀ j, sl F j ⊗ Δ[1] ⟶ sl F j) {k₀ : KJ J}
    (x₀ : F.obj k₀) : HClosed H (genSub F H x₀) := by
  rintro j Δ ⟨x, e⟩ ⟨t, rfl⟩
  exact ⟨.htp j Δ e t, rfl⟩

def UU (k₀ : KJ J) : KJ J ⥤ Type where
  obj k := ∀ k' : KJ J, (k ⟶ k') → Tm k₀ k'
  map f := TypeCat.ofHom fun w k' g => w k' (f ≫ g)
  map_id k := by
    ext w k' g
    simp
  map_comp f g := by
    ext w k' h
    simp

noncomputable def embU (F : KJ J ⥤ Type) (H : ∀ j, sl F j ⊗ Δ[1] ⟶ sl F j) {k₀ : KJ J}
    (x₀ : F.obj k₀) : (genSub F H x₀).toFunctor ⟶ UU k₀ where
  app k := TypeCat.ofHom fun x k' g => ((genSub F H x₀).map g x.2).choose
  naturality k k' f := by
    ext x
    funext k'' g
    change ((genSub F H x₀).map g ((genSub F H x₀).map f x.2)).choose =
      ((genSub F H x₀).map (f ≫ g) x.2).choose
    have e : F.map g (F.map f x.1) = F.map (f ≫ g) x.1 := by rw [Functor.map_comp_apply]
    congr 1
    rw [e]

lemma embU_inj (F : KJ J ⥤ Type) (H : ∀ j, sl F j ⊗ Δ[1] ⟶ sl F j) {k₀ : KJ J}
    (x₀ : F.obj k₀) (k : KJ J) : Function.Injective ((embU F H x₀).app k) := by
  intro x y h
  have h1 := congrFun (congrFun h k) (𝟙 k)
  have hx := ((genSub F H x₀).map (𝟙 k) x.2).choose_spec
  have hy := ((genSub F H x₀).map (𝟙 k) y.2).choose_spec
  apply Subtype.ext
  have h2 : F.map (𝟙 k) x.1 = F.map (𝟙 k) y.1 := hx.symm.trans ((congrArg _ h1).trans hy)
  simpa using h2

end Alpha2
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Alpha3

variable {J : Type} [SmallCategory J]

lemma map_map_eq {K : Type} [SmallCategory K] (Z : K ⥤ Type) {a b c d : K} (f₁ : a ⟶ b)
    (f₂ : b ⟶ d) (g₁ : a ⟶ c) (g₂ : c ⟶ d) (h : f₁ ≫ f₂ = g₁ ≫ g₂) (y : Z.obj a) :
    Z.map f₂ (Z.map f₁ y) = Z.map g₂ (Z.map g₁ y) := by
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, h]

def yo (j : J) : KJ J ⥤ Type where
  obj k := (j ⟶ k.1)
  map f := TypeCat.ofHom fun g => g ≫ f.1
  map_id k := by
    ext g
    simp
  map_comp f g := by
    ext h
    simp

def InjIdx (J : Type) [SmallCategory J] : Type :=
  Σ k₀ : KJ J, {p : Subfunctor (UU k₀) × Subfunctor (UU k₀) //
    ∀ j, IsDR (slSub (p.2.preimage p.1.ι) j)}

def gen0 (J : Type) [SmallCategory J] : Gen (KJ J) where
  ι := (Σ (_ : J) (n : ℕ), Fin (n + 2)) ⊕ InjIdx J
  C := Sum.elim (fun a => prodF (yo a.1) (pb Δ[a.2.1 + 1])) (fun a => a.2.1.1.toFunctor)
  D := fun a => match a with
    | .inl a => boxS ⊥ (pbSub (horn.{0} (a.2.1 + 1) a.2.2))
    | .inr a => a.2.1.2.preimage a.2.1.1.ι

lemma good_gen0 : GoodGen (gen0 J) := by
  rintro (a | a) j
  · have h := (horn_isDR a.2.2).unionProd_right (slSub (⊥ : Subfunctor (yo a.1)) j)
    rw [← slSub_boxS] at h
    exact h
  · exact a.2.2 j

open modelCategoryQuillen HomotopicalAlgebra in
lemma kan_sl {Z : KJ J ⥤ Type}
    (h : ∀ (j : J) (n : ℕ) (k : Fin (n + 2)), Ext Z (prodF (yo j) (pb Δ[n + 1]))
      (boxS ⊥ (pbSub (horn.{0} (n + 1) k)))) (j : J) : KanComplex (sl Z j) := by
  have key : ∀ (n : ℕ) (k : Fin (n + 2)), HasLiftingProperty (horn.{0} (n + 1) k).ι
      (terminal.from (sl Z j)) := by
    intro n k
    constructor
    intro t b sq
    let Λ : (Δ[n + 1] : SSet.{0}).Subcomplex := horn.{0} (n + 1) k
    have tn : ∀ {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') (l : (Λ : SSet.{0}).obj Δ),
        t.app Δ' ((Λ : SSet.{0}).map θ l) =
          Z.map (Prod.mkHom (𝟙 j) θ : ((j, Δ) : KJ J) ⟶ (j, Δ')) (t.app Δ l) := fun θ l =>
      ConcreteCategory.congr_hom (t.naturality θ) l
    obtain ⟨v, hv⟩ := h j n k (mkHom _ (fun k' p hp =>
        Z.map (Prod.mkHom p.1 (𝟙 k'.2) : ((j, k'.2) : KJ J) ⟶ k')
          (t.app k'.2 ⟨p.2, hp.resolve_left (fun h' => h')⟩)) (by
      intro k' k'' f p hp
      have e := tn f.2 ⟨p.2, hp.resolve_left (fun h' => h')⟩
      change Z.map (Prod.mkHom (p.1 ≫ f.1) (𝟙 k''.2) : ((j, k''.2) : KJ J) ⟶ k'')
        (t.app k''.2 ((Λ : SSet.{0}).map f.2 ⟨p.2, hp.resolve_left (fun h' => h')⟩)) = _
      rw [e]
      exact map_map_eq Z _ _ _ _ (by ext <;> simp) _))
    have vn : ∀ {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') (l : (Δ[n + 1] : SSet.{0}).obj Δ),
        v.app (j, Δ') ((𝟙 j, (Δ[n + 1] : SSet.{0}).map θ l) :
          (prodF (yo j) (pb Δ[n + 1])).obj (j, Δ')) =
        Z.map (Prod.mkHom (𝟙 j) θ : ((j, Δ) : KJ J) ⟶ (j, Δ'))
          (v.app (j, Δ) ((𝟙 j, l) : (prodF (yo j) (pb Δ[n + 1])).obj (j, Δ))) := fun θ l => by
      have := ConcreteCategory.congr_hom
        (v.naturality (Prod.mkHom (𝟙 j) θ : ((j, _) : KJ J) ⟶ (j, _)))
        ((𝟙 j, l) : (prodF (yo j) (pb Δ[n + 1])).obj (j, _))
      refine Eq.trans ?_ this
      change v.app _ _ = v.app _ _
      congr 1
      exact Prod.ext (Category.id_comp (𝟙 j)).symm rfl
    refine ⟨⟨⟨{ app := fun Δ => TypeCat.ofHom fun l =>
                  v.app (j, Δ) ((𝟙 j, l) : (prodF (yo j) (pb Δ[n + 1])).obj (j, Δ))
                naturality := fun Δ Δ' θ => by
                  ext l
                  exact vn θ l }, ?_, terminal.hom_ext _ _⟩⟩⟩
    ext Δ ⟨l, hl⟩
    refine (papp_congr hv (j, Δ) ⟨(𝟙 j, l), Or.inr hl⟩).trans ?_
    exact ConcreteCategory.congr_hom (Z.map_id (j, Δ)) (t.app Δ ⟨l, hl⟩)
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨k⟩⟩ := hf
  exact key n k

lemma RObj_ext (G : Gen (KJ J)) (Y : KJ J ⥤ Type) (a : G.ι) :
    Ext (RObj G Y) (G.C a) (G.D a) := by
  intro u
  have hn : ∀ (k' k'' : KJ J) (f : k' ⟶ k'') (c' : (G.C a).obj k') (h : c' ∈ (G.D a).obj k'),
      NF.act f (u.app k' ⟨c', h⟩).1 = (u.app k'' ⟨(G.C a).map f c', (G.D a).map f h⟩).1 :=
    fun k' k'' f c' h => by
      have e := ConcreteCategory.congr_hom (u.naturality f) (⟨c', h⟩ : (G.D a).toFunctor.obj k')
      exact (congrArg Subtype.val e).symm
  refine ⟨cellMap a (fun k c h => (u.app k ⟨c, h⟩).1) (fun k c h => (u.app k ⟨c, h⟩).2) hn, ?_⟩
  ext k ⟨c, hc⟩
  have e := cellMap_pos a (fun k c h => (u.app k ⟨c, h⟩).1) (fun k c h => (u.app k ⟨c, h⟩).2)
    hn c hc
  exact e.trans (Subtype.ext rfl)

end Alpha3
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Alpha4

variable {J : Type} [SmallCategory J]

theorem injFib_of_ext {Z : KJ J ⥤ Type}
    (hZ : ∀ a, Ext Z ((gen0 J).C a) ((gen0 J).D a)) : InjFib (cur Z) := by
  intro A B i hi
  obtain ⟨hcof, hw⟩ := hi
  constructor
  intro u b sq
  have hinj := inj_of_cof i hcof
  let G := gen0 J
  let A' := RObj G (unc A)
  let B' := RObj G (unc B)
  let i' : A' ⟶ B' := RMap G (uncMap i)
  have hi' : ∀ k, Function.Injective (i'.app k) := fun k x y h =>
    Subtype.ext (NF.map_injective (uncMap i) hinj x.1 y.1 (congrArg Subtype.val h))
  obtain ⟨u', hu'⟩ := ext_mono (Rη G (unc A))
    (fun k x y h => by
      have h1 : NF.inl (G := G) (Y := unc A) (k := k) x = NF.inl y := congrArg Subtype.val h
      injection h1)
    (zLLP₀ hZ) (uncMap u ≫ (uncCur Z).hom)
  have hhorn : ∀ (Y : KJ J ⥤ Type) (j : J), KanComplex (sl (RObj G Y) j) := fun Y j =>
    kan_sl (fun j n k => RObj_ext G Y (Sum.inl ⟨j, n, k⟩)) j
  let A₁ : Subfunctor B' := Subfunctor.range i'
  have hdata : ∀ j, ∃ H : sl B' j ⊗ Δ[1] ⟶ sl B' j, ι₀ ≫ H = 𝟙 _ ∧
      Subcomplex.range (ι₁ ≫ H) ≤ slSub A₁ j ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (p : (sl B' j ⊗ Δ[1]).obj Δ),
        p.1 ∈ (slSub A₁ j).obj Δ → H.app Δ p ∈ (slSub A₁ j).obj Δ := by
    intro j
    have := hhorn (unc B) j
    let θ : sl A' j ⟶ ((slSub A₁ j : (sl B' j).Subcomplex) : SSet.{0}) :=
      Subcomplex.lift ((curMap i').app j) (by
        rintro Δ _ ⟨x, rfl⟩
        exact ⟨x, rfl⟩)
    have : ∀ Δ, IsIso (θ.app Δ) := fun Δ => (isIso_iff_bijective _).2
      ⟨fun x y h => hi' (j, Δ) (congrArg (fun t : ((slSub A₁ j : (sl B' j).Subcomplex) :
        SSet.{0}).obj Δ => t.1) h), fun ⟨t, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩⟩
    have : IsIso θ := NatIso.isIso_of_isIso_app θ
    have := hhorn (unc A) j
    have : KanComplex ((slSub A₁ j : (sl B' j).Subcomplex) : SSet.{0}) :=
      kan_of_iso (asIso θ).symm
    have hθ : hwe θ := hwe_of_he θ (inv θ) (Or.inl (Htpy.of_eq (IsIso.hom_inv_id θ)))
      (Or.inl (Htpy.of_eq (IsIso.inv_hom_id θ)))
    have h1 : hwe ((curMap i').app j) := hwe_of_comp_left (η_hwe good_gen0 A j) (by
      have e : (ηC G A).app j ≫ (curMap i').app j = i.app j ≫ (ηC G B).app j := rfl
      rw [e]
      exact hwe_comp (hw j) (η_hwe good_gen0 B j))
    have h2 : hwe (slSub A₁ j).ι := hwe_of_comp_left hθ h1
    exact sdr_of_hwe (slSub A₁ j) h2
  choose H hH0 hH1 hHp using hdata
  have key : Ext Z B' A₁ := by
    let I := {T : Subfunctor B' // A₁ ≤ T ∧ HClosed H T}
    refine zorn_ext (I := I) (fun T => T.1) (fun T T' => T.1 ≤ T'.1) (fun _ => le_rfl)
      (fun h h' => h.trans h') (fun h => h) ?_ ?_ ⟨A₁, le_rfl, fun j Δ p hp => hHp j Δ p hp⟩
    · intro ι _ c _
      refine ⟨⟨⨆ a, (c a).1, (c (Classical.arbitrary ι)).2.1.trans
        (le_iSup (fun a => (c a).1) _), ?_⟩, fun a => le_iSup (fun a => (c a).1) a, le_rfl⟩
      intro j Δ p hp
      rw [Subfunctor.iSup_obj] at hp ⊢
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hp
      exact Set.mem_iUnion.2 ⟨a, (c a).2.2 j Δ p ha⟩
    · rintro ⟨T, hAT, hT⟩ uT hne
      obtain ⟨k₀, x₀, hx₀⟩ : ∃ (k₀ : KJ J) (x₀ : B'.obj k₀), x₀ ∉ T.obj k₀ := by
        by_contra h
        exact hne (top_unique fun k x _ => by_contra fun hx => h ⟨k, x, hx⟩)
      let C := genSub B' H x₀
      have hC : HClosed H C := genSub_closed B' H x₀
      let D : Subfunctor C.toFunctor := T.preimage C.ι
      have drC : ∀ j, IsDR (slSub D j) := by
        intro j
        let HC : sl C.toFunctor j ⊗ Δ[1] ⟶ sl C.toFunctor j :=
          { app := fun Δ => TypeCat.ofHom fun p =>
              ⟨(H j).app Δ ((p.1.1, p.2) : (sl B' j ⊗ Δ[1]).obj Δ),
                hC j Δ ((p.1.1, p.2) : (sl B' j ⊗ Δ[1]).obj Δ) p.1.2⟩
            naturality := fun Δ Δ' θ => by
              ext p
              have e := ConcreteCategory.congr_hom ((H j).naturality θ)
                ((p.1.1, p.2) : (sl B' j ⊗ Δ[1]).obj Δ)
              exact Subtype.ext e }
        refine ⟨HC, Or.inl ⟨?_, ?_⟩, ?_⟩
        · ext Δ x
          exact Subtype.ext (app_congr (hH0 j) Δ x.1)
        · rintro Δ _ ⟨x, rfl⟩
          exact hAT _ (hH1 j Δ ⟨x.1, rfl⟩)
        · rintro Δ ⟨x, e⟩ hx
          exact hT j Δ ((x.1, e) : (sl B' j ⊗ Δ[1]).obj Δ) hx
      have hExt : Ext Z C.toFunctor D := by
        let e₀ := embU B' H x₀
        have hinjU := embU_inj B' H x₀
        let CU : Subfunctor (UU k₀) := Subfunctor.range e₀
        let DU : Subfunctor (UU k₀) := Subfunctor.range (D.ι ≫ e₀)
        let τ : C.toFunctor ⟶ CU.toFunctor := Subfunctor.lift e₀ le_rfl
        have : ∀ k, IsIso (τ.app k) := fun k => (isIso_iff_bijective _).2
          ⟨fun x y h => hinjU k (congrArg Subtype.val h), fun ⟨t, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩⟩
        have : IsIso τ := NatIso.isIso_of_isIso_app τ
        have hD : D = (DU.preimage CU.ι).preimage (asIso τ).hom := by
          ext k x
          constructor
          · intro hx
            exact ⟨⟨x, hx⟩, rfl⟩
          · rintro ⟨⟨y, hy⟩, h⟩
            have : y = x := hinjU k h
            exact this ▸ hy
        have hDR : ∀ j, IsDR (slSub (DU.preimage CU.ι) j) := fun j =>
          IsDR.of_iso (slIsoOf (asIso τ) j) (slSub D j) _
            (congrArg (fun S => slSub S j) hD) (drC j)
        rw [hD]
        exact Ext.of_iso (asIso τ) _ (hZ (Sum.inr ⟨k₀, ⟨(CU, DU), hDR⟩⟩))
      obtain ⟨vC, hvC⟩ := hExt (Subfunctor.lift (D.ι ≫ C.ι) (by
        rintro k _ ⟨x, rfl⟩
        exact x.2) ≫ uT)
      obtain ⟨w, hw'⟩ := glue2 T C uT vC (fun k x hs ht =>
        (papp_congr hvC k ⟨⟨x, ht⟩, hs⟩).symm)
      refine ⟨⟨T ⊔ C, hAT.trans le_sup_left, ?_⟩, w, le_sup_left,
        fun h => hx₀ ((h k₀ (Or.inr ⟨.gen, rfl⟩))), hw'⟩
      rintro j Δ p (hp | hp)
      · exact Or.inl (hT j Δ p hp)
      · exact Or.inr (hC j Δ p hp)
  obtain ⟨v', hv'⟩ := ext_mono i' hi' key u'
  refine ⟨⟨⟨toCur (Rη G (unc B) ≫ v'), uncMap_inj ?_, terminal.hom_ext _ _⟩⟩⟩
  rw [← cancel_mono (uncCur Z).hom, ← hu', ← hv']
  rfl

end Alpha4
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Cyl

variable {J : Type} [SmallCategory J]

lemma vtx1_data : ∃ H : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[1], ι₀ ≫ H = 𝟙 _ ∧
    Subcomplex.range (ι₁ ≫ H) ≤ vtx 1 ∧
    ∀ (Δ : SimplexCategoryᵒᵖ) (p : ((Δ[1] : SSet.{0}) ⊗ Δ[1]).obj Δ),
      p.1 ∈ (vtx 1).obj Δ → H.app Δ p ∈ (vtx 1).obj Δ := by
  refine ⟨mixMap OrderHom.id ⟨fun _ => 1, fun _ _ _ => le_rfl⟩ (fun v => Fin.le_last v),
    mixMap_ι₀ _ _, ?_, ?_⟩
  · rintro Δ _ ⟨a, rfl⟩
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ m => ?_
    exact (stdSimplex.mem_face_iff _ _).2 fun i => by simp; rfl
  · rintro Δ ⟨a, t⟩ ha
    induction Δ using Opposite.rec with | _ Δ => ?_
    induction Δ using SimplexCategory.rec with | _ m => ?_
    rw [stdSimplex.mem_face_iff] at ha ⊢
    intro i
    have := ha i
    simp only [Finset.mem_singleton] at this ⊢
    show (if t i = 0 then a i else 1) = 1
    split_ifs
    · exact this
    · rfl

noncomputable def cc0 (Δ : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{0}).obj Δ :=
  (ι₀.app Δ (stdSimplex.const 1 0 Δ)).2

lemma cc0_eq {X : SSet.{0}} {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ) : (ι₀.app Δ x).2 = cc0 Δ := rfl

lemma cc0_map {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') :
    (Δ[1] : SSet.{0}).map θ (cc0 Δ) = cc0 Δ' := c0_map θ (stdSimplex.const 1 0 Δ)

lemma cc0_not_mem (Δ : SimplexCategoryᵒᵖ) : cc0 Δ ∉ (vtx 1).obj Δ := by
  induction Δ using Opposite.rec with | _ Δ => ?_
  induction Δ using SimplexCategory.rec with | _ m => ?_
  intro h
  have h1 := (stdSimplex.mem_face_iff _ _).1 h 0
  simp only [Finset.mem_singleton] at h1
  have h0 : ((cc0 (op ⦋m⦌) (0 : Fin (m + 1)) : Fin 2) : ℕ) = 0 := rfl
  have := congrArg Fin.val h1
  simp only [Fin.val_one] at this
  omega

variable {F G' : KJ J ⥤ Type}

def cylObj (_ : F ⟶ G') (k : KJ J) : Type :=
  {x : F.obj k × (Δ[1] : SSet.{0}).obj k.2 // x.2 ∉ (vtx 1).obj k.2} ⊕ G'.obj k

open Classical in
noncomputable def cylMk (s : F ⟶ G') (k : KJ J) (x : F.obj k) (e : (Δ[1] : SSet.{0}).obj k.2) :
    cylObj s k :=
  if h : e ∈ (vtx 1).obj k.2 then .inr (s.app k x) else .inl ⟨(x, e), h⟩

noncomputable def cylAct (s : F ⟶ G') {k k' : KJ J} (f : k ⟶ k') : cylObj s k → cylObj s k'
  | .inl x => cylMk s k' (F.map f x.1.1) ((Δ[1] : SSet.{0}).map f.2 x.1.2)
  | .inr y => .inr (G'.map f y)

lemma cylMk_pos (s : F ⟶ G') (k : KJ J) (x : F.obj k) (e : (Δ[1] : SSet.{0}).obj k.2)
    (h : e ∈ (vtx 1).obj k.2) : cylMk s k x e = .inr (s.app k x) := dif_pos h

lemma cylMk_neg (s : F ⟶ G') (k : KJ J) (x : F.obj k) (e : (Δ[1] : SSet.{0}).obj k.2)
    (h : e ∉ (vtx 1).obj k.2) : cylMk s k x e = .inl ⟨(x, e), h⟩ := dif_neg h

lemma cylAct_mk (s : F ⟶ G') {k k' : KJ J} (f : k ⟶ k') (x : F.obj k)
    (e : (Δ[1] : SSet.{0}).obj k.2) :
    cylAct s f (cylMk s k x e) = cylMk s k' (F.map f x) ((Δ[1] : SSet.{0}).map f.2 e) := by
  by_cases h : e ∈ (vtx 1).obj k.2
  · have h' : (Δ[1] : SSet.{0}).map f.2 e ∈ (vtx 1).obj k'.2 := (vtx 1).map f.2 h
    rw [cylMk_pos s k x e h, cylMk_pos s k' _ _ h']
    exact congrArg Sum.inr (ConcreteCategory.congr_hom (s.naturality f) x).symm
  · rw [cylMk_neg s k x e h]
    rfl

lemma cylMk_inl (s : F ⟶ G') (k : KJ J)
    (x : {x : F.obj k × (Δ[1] : SSet.{0}).obj k.2 // x.2 ∉ (vtx 1).obj k.2}) :
    cylMk s k x.1.1 x.1.2 = .inl x := dif_neg x.2

noncomputable def CylF (s : F ⟶ G') : KJ J ⥤ Type where
  obj k := cylObj s k
  map f := TypeCat.ofHom (cylAct s f)
  map_id k := by
    ext (x | y)
    · change cylMk s k (F.map (𝟙 k) x.1.1) ((Δ[1] : SSet.{0}).map (𝟙 k.2) x.1.2) = .inl x
      rw [F.map_id, (Δ[1] : SSet.{0}).map_id]
      exact cylMk_inl s k x
    · exact congrArg Sum.inr (ConcreteCategory.congr_hom (G'.map_id k) y)
  map_comp {k k' k''} f g := by
    ext (x | y)
    · change cylMk s k'' (F.map (f ≫ g) x.1.1) ((Δ[1] : SSet.{0}).map (f.2 ≫ g.2) x.1.2) =
        cylAct s g (cylMk s k' (F.map f x.1.1) ((Δ[1] : SSet.{0}).map f.2 x.1.2))
      rw [cylAct_mk, Functor.map_comp_apply, Functor.map_comp_apply]
    · exact congrArg Sum.inr (ConcreteCategory.congr_hom (G'.map_comp f g) y)

noncomputable def cylIn (s : F ⟶ G') : F ⟶ CylF s where
  app k := TypeCat.ofHom fun x => .inl ⟨(x, cc0 k.2), cc0_not_mem k.2⟩
  naturality k k' f := by
    ext x
    change Sum.inl _ = cylMk s k' (F.map f x) ((Δ[1] : SSet.{0}).map f.2 (cc0 k.2))
    rw [cc0_map, cylMk_neg s k' _ _ (cc0_not_mem k'.2)]
    rfl

def cylPr (s : F ⟶ G') : CylF s ⟶ G' where
  app k := TypeCat.ofHom fun z => match z with
    | .inl x => s.app k x.1.1
    | .inr y => y
  naturality k k' f := by
    ext (x | y)
    · change (match cylMk s k' (F.map f x.1.1) ((Δ[1] : SSet.{0}).map f.2 x.1.2) with
        | .inl x => s.app k' x.1.1
        | .inr y => y) = G'.map f (s.app k x.1.1)
      by_cases h : (Δ[1] : SSet.{0}).map f.2 x.1.2 ∈ (vtx 1).obj k'.2
      · rw [cylMk_pos s k' _ _ h]
        exact ConcreteCategory.congr_hom (s.naturality f) x.1.1
      · rw [cylMk_neg s k' _ _ h]
        exact ConcreteCategory.congr_hom (s.naturality f) x.1.1
    · rfl

def cylSec (s : F ⟶ G') : G' ⟶ CylF s where
  app k := TypeCat.ofHom fun y => .inr y

lemma cylIn_pr (s : F ⟶ G') : cylIn s ≫ cylPr s = s := rfl

lemma cylSec_pr (s : F ⟶ G') : cylSec s ≫ cylPr s = 𝟙 _ := rfl

lemma cylIn_inj (s : F ⟶ G') (k : KJ J) : Function.Injective ((cylIn s).app k) := by
  intro x y h
  have h1 : (Sum.inl ⟨(x, cc0 k.2), cc0_not_mem k.2⟩ : cylObj s k) =
      .inl ⟨(y, cc0 k.2), cc0_not_mem k.2⟩ := h
  injection h1 with h2
  exact congrArg (fun z => z.1.1) h2

end Cyl
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Cyl2

variable {J : Type} [SmallCategory J] {F G' : KJ J ⥤ Type}

lemma cylSec_DR (s : F ⟶ G') (j : J) : IsDR (slSub (Subfunctor.range (cylSec s)) j) := by
  obtain ⟨m, hm0, hm1, hmp⟩ := vtx1_data
  let Hf : ∀ Δ : SimplexCategoryᵒᵖ, (sl (CylF s) j ⊗ Δ[1]).obj Δ → (sl (CylF s) j).obj Δ :=
    fun Δ p => match p.1 with
      | .inl x => cylMk s (j, Δ) x.1.1 (m.app Δ ((x.1.2, p.2) : ((Δ[1] : SSet.{0}) ⊗ Δ[1]).obj Δ))
      | .inr y => .inr y
  have key : ∀ (Δ : SimplexCategoryᵒᵖ) (x : F.obj (j, Δ)) (e t : (Δ[1] : SSet.{0}).obj Δ),
      Hf Δ ((cylMk s (j, Δ) x e, t) : (sl (CylF s) j ⊗ Δ[1]).obj Δ) =
        cylMk s (j, Δ) x (m.app Δ ((e, t) : ((Δ[1] : SSet.{0}) ⊗ Δ[1]).obj Δ)) := by
    intro Δ x e t
    by_cases h : e ∈ (vtx 1).obj Δ
    · rw [cylMk_pos s (j, Δ) x e h, cylMk_pos s (j, Δ) x _ (hmp Δ (e, t) h)]
    · rw [cylMk_neg s (j, Δ) x e h]
  let H : sl (CylF s) j ⊗ Δ[1] ⟶ sl (CylF s) j :=
    { app := fun Δ => TypeCat.ofHom (Hf Δ)
      naturality := fun Δ Δ' θ => by
        ext ⟨(x | y), t⟩
        · have e1 := key Δ' (F.map (Prod.mkHom (𝟙 j) θ : ((j, Δ) : KJ J) ⟶ (j, Δ')) x.1.1)
            ((Δ[1] : SSet.{0}).map θ x.1.2) ((Δ[1] : SSet.{0}).map θ t)
          have e2 := cylAct_mk s (Prod.mkHom (𝟙 j) θ : ((j, Δ) : KJ J) ⟶ (j, Δ')) x.1.1
            (m.app Δ ((x.1.2, t) : ((Δ[1] : SSet.{0}) ⊗ Δ[1]).obj Δ))
          have e3 : m.app Δ' (((Δ[1] : SSet.{0}).map θ x.1.2, (Δ[1] : SSet.{0}).map θ t) :
              ((Δ[1] : SSet.{0}) ⊗ Δ[1]).obj Δ') =
              (Δ[1] : SSet.{0}).map θ (m.app Δ ((x.1.2, t) : ((Δ[1] : SSet.{0}) ⊗ Δ[1]).obj Δ)) :=
            ConcreteCategory.congr_hom (m.naturality θ)
              ((x.1.2, t) : ((Δ[1] : SSet.{0}) ⊗ Δ[1]).obj Δ)
          rw [e3] at e1
          exact e1.trans e2.symm
        · rfl }
  refine ⟨H, Or.inl ⟨?_, ?_⟩, ?_⟩
  · ext Δ (x | y)
    · change cylMk s (j, Δ) x.1.1 (m.app Δ (ι₀.app Δ x.1.2)) = .inl x
      rw [show m.app Δ (ι₀.app Δ x.1.2) = x.1.2 from app_congr hm0 Δ x.1.2]
      exact cylMk_inl s (j, Δ) x
    · rfl
  · rintro Δ _ ⟨(x | y), rfl⟩
    · have e := cylMk_pos s (j, Δ) x.1.1 (m.app Δ (ι₁.app Δ x.1.2)) (hm1 Δ ⟨x.1.2, rfl⟩)
      exact ⟨_, e.symm⟩
    · exact ⟨y, rfl⟩
  · rintro Δ ⟨z, t⟩ ⟨y, rfl⟩
    exact ⟨y, rfl⟩

end Cyl2

section PreS

variable {J : Type} [SmallCategory J]

lemma preS_comp {A B C : J ⥤ SSet.{0}} (f : A ⟶ B) (g : B ⟶ C) (Z : J ⥤ SSet.{0}) :
    preS (f ≫ g) Z = preS g Z ≫ preS f Z := by
  have h1 := Φ_precomp (Z := Z) (f ≫ g) (𝟙 (MapS C Z))
  have h2 := Φ_precomp (Z := Z) f (𝟙 _ ≫ preS g Z)
  have h3 := Φ_precomp (Z := Z) g (𝟙 (MapS C Z))
  rw [Category.id_comp] at h1 h2 h3
  rw [h3] at h2
  exact Φ_inj (h1.trans h2.symm)

lemma preS_id (A Z : J ⥤ SSet.{0}) : preS (𝟙 A) Z = 𝟙 _ := by
  have h1 := Φ_precomp (Z := Z) (𝟙 A) (𝟙 (MapS A Z))
  rw [Category.id_comp] at h1
  exact Φ_inj h1

lemma hwe_id (X : SSet.{0}) : hwe (𝟙 X) :=
  hwe_of_he (𝟙 X) (𝟙 X) (Or.inl (Htpy.of_eq (Category.id_comp _)))
    (Or.inl (Htpy.of_eq (Category.id_comp _)))

end PreS
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section SPart

variable {J : Type} [SmallCategory J]

def prodIsoL {K : Type} [SmallCategory K] {F F' : K ⥤ Type} (e : F ≅ F') (P : K ⥤ Type) :
    prodF F P ≅ prodF F' P where
  hom := prodMap e.hom P
  inv := prodMap e.inv P
  hom_inv_id := by
    ext k ⟨x, p⟩
    exact Prod.ext (papp_congr e.hom_inv_id k x) rfl
  inv_hom_id := by
    ext k ⟨x, p⟩
    exact Prod.ext (papp_congr e.inv_hom_id k x) rfl

lemma ext_cur_range {Y : J ⥤ SSet.{0}} {F Z P : KJ J ⥤ Type} (ψ : unc Y ⟶ F) (M : Subfunctor P)
    (h : Ext Z (prodF F P) (boxS (Subfunctor.range ψ) M)) :
    Ext Z (prodF (unc (cur F)) P) (boxS (Subfunctor.range (uncMap (toCur ψ))) M) :=
  Ext.of_iso (prodIsoL (uncCur F) P) _ h

def assocIso (F : KJ J ⥤ Type) (L L' : SSet.{0}) :
    prodF (prodF F (pb L)) (pb L') ≅ prodF F (pb (L ⊗ L')) where
  hom := { app := fun k => TypeCat.ofHom fun x => (x.1.1, ((x.1.2, x.2) : (L ⊗ L').obj k.2)) }
  inv := { app := fun k => TypeCat.ofHom fun x => ((x.1, x.2.1), x.2.2) }

variable {A B : J ⥤ SSet.{0}} (s : A ⟶ B)

noncomputable def cyC : J ⥤ SSet.{0} := cur (CylF (uncMap s))

noncomputable def cyIn : A ⟶ cyC s := toCur (cylIn (uncMap s))

noncomputable def cyPr : cyC s ⟶ B := ofCur (cylPr (uncMap s))

noncomputable def cySec : B ⟶ cyC s := toCur (cylSec (uncMap s))

lemma cyIn_pr : cyIn s ≫ cyPr s = s := uncMap_inj rfl

lemma cySec_pr : cySec s ≫ cyPr s = 𝟙 B := uncMap_inj rfl

lemma cyIn_inj (k : KJ J) : Function.Injective ((uncMap (cyIn s)).app k) :=
  cylIn_inj (uncMap s) k

lemma vtx_isDR (ε : Fin 2) : IsDR (vtx ε) := by
  fin_cases ε
  · exact vtx0_isDR
  · exact vtx1_isDR

lemma pre_cyPr_hwe {Z : J ⥤ SSet.{0}} (hZ : InjFib Z) : hwe (preS (cyPr s) Z) := by
  have hDR : ∀ j, IsDR (slSub (Subfunctor.range (uncMap (cySec s))) j) := fun j =>
    IsDR.of_iso (slIsoOf (uncCur (CylF (uncMap s))) j).symm
      (slSub (Subfunctor.range (cylSec (uncMap s))) j) _ rfl (cylSec_DR (uncMap s) j)
  have hσ : hwe (preS (cySec s) Z) := hwe_of_rlp _ (by
    rintro _ _ _ ⟨n⟩
    exact lift_of_ext (cySec s) (fun k x y h => Sum.inr.inj h) _
      (bridge _ hZ (box_hwe_left _ _ hDR)))
  have e : preS (cyPr s) Z ≫ preS (cySec s) Z = 𝟙 _ := by
    rw [← preS_comp, cySec_pr, preS_id]
  exact hwe_of_comp_right hσ (e ▸ hwe_id _)

lemma local_of_ext {Z : J ⥤ SSet.{0}} (hZ : InjFib Z)
    (hE : ∀ n : ℕ, Ext (unc Z) (prodF (unc (cyC s)) (pb Δ[n]))
      (boxS (Subfunctor.range (uncMap (cyIn s)))
        (pbSub (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex)))) : hwe (preS s Z) := by
  have h1 : hwe (preS (cyIn s) Z) := hwe_of_rlp _ (by
    rintro _ _ _ ⟨n⟩
    exact lift_of_ext (cyIn s) (cyIn_inj s) _ (hE n))
  have h2 := hwe_comp (pre_cyPr_hwe s hZ) h1
  rwa [← preS_comp, cyIn_pr] at h2

lemma ext_of_local {Z : J ⥤ SSet.{0}} (hZ : InjFib Z) (hs : hwe (preS s Z)) {L L' : SSet.{0}}
    (M : L.Subcomplex) (M' : L'.Subcomplex) :
    Ext (unc Z) (prodF (prodF (unc (cyC s)) (pb L)) (pb L'))
      (boxS (boxS (Subfunctor.range (uncMap (cyIn s))) (pbSub M)) (pbSub M')) := by
  have e : preS (cyPr s) Z ≫ preS (cyIn s) Z = preS s Z := by rw [← preS_comp, cyIn_pr]
  have hq : hwe (preS (cyIn s) Z) := hwe_of_comp_left (pre_cyPr_hwe s hZ) (e ▸ hs)
  have := kan_mapS (X := cyC s) hZ
  have := kan_mapS (X := A) hZ
  have hr := triv_of_hwe_fib (preS (cyIn s) Z) hq (fun X Q ε =>
    lift_of_ext (cyIn s) (cyIn_inj s) _
      (bridge _ hZ (box_hwe_right _ _ ((vtx_isDR ε).unionProd_right Q))))
  rw [← rlp_monomorphisms] at hr
  have hl := hr (M.unionProd M').ι (MorphismProperty.monomorphisms.infer_property _)
  have h := Ext.of_iso (assocIso (unc (cyC s)) L L') _ (ext_of_lift (cyIn s) (M.unionProd M') hl)
  have e2 : boxS (boxS (Subfunctor.range (uncMap (cyIn s))) (pbSub M)) (pbSub M') =
      (boxS (Subfunctor.range (uncMap (cyIn s))) (pbSub (M.unionProd M'))).preimage
        (assocIso (unc (cyC s)) L L').hom := by
    ext k ⟨⟨x, l⟩, l'⟩
    refine Iff.trans ?_ (or_congr Iff.rfl (Subcomplex.mem_unionProd_iff M M' (n := k.2)
      ((l, l') : (L ⊗ L').obj k.2)).symm)
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
  rw [e2]
  exact h

end SPart
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Final

variable {J : Type} [SmallCategory J]

def genSum {K : Type} [SmallCategory K] (G₁ G₂ : Gen K) : Gen K where
  ι := G₁.ι ⊕ G₂.ι
  C := Sum.elim G₁.C G₂.C
  D := fun a => match a with
    | .inl a => G₁.D a
    | .inr a => G₂.D a

noncomputable def genS {ιS : Type} {sA sB : ιS → (J ⥤ SSet.{0})} (s : ∀ a, sA a ⟶ sB a) :
    Gen (KJ J) where
  ι := ιS × ℕ
  C := fun a => prodF (unc (cyC (s a.1))) (pb Δ[a.2])
  D := fun a => boxS (Subfunctor.range (uncMap (cyIn (s a.1))))
    (pbSub (∂Δ[a.2] : (Δ[a.2] : SSet.{0}).Subcomplex))

noncomputable def RR (G : Gen (KJ J)) : (J ⥤ SSet.{0}) ⥤ (J ⥤ SSet.{0}) where
  obj Y := cur (RObj G (unc Y))
  map φ := curMap (RMap G (uncMap φ))
  map_id Y := by
    ext j Δ x
    exact Subtype.ext (NF.map_id x.1)
  map_comp φ ψ := by
    ext j Δ x
    exact Subtype.ext (NF.map_comp (uncMap φ) (uncMap ψ) x.1)

noncomputable def RRη (G : Gen (KJ J)) : 𝟭 (J ⥤ SSet.{0}) ⟶ RR G where
  app Y := ηC G Y
  naturality Y Y' φ := by
    ext j Δ x
    rfl

lemma ηC_inj (G : Gen (KJ J)) (Y : J ⥤ SSet.{0}) (k : KJ J) :
    Function.Injective ((uncMap (ηC G Y)).app k) := by
  intro x y h
  have h1 : NF.inl (G := G) (Y := unc Y) (k := k) x = NF.inl y := congrArg Subtype.val h
  injection h1

theorem main (S : MorphismProperty (J ⥤ SSet.{0})) {ιS : Type} {sA sB : ιS → (J ⥤ SSet.{0})}
    (s : ∀ a, sA a ⟶ sB a) (h1 : ∀ a, S (s a))
    (h2 : ∀ {A B : J ⥤ SSet.{0}} (f : A ⟶ B), S f → ∃ a, Arrow.mk f = Arrow.mk (s a)) :
    ∃ (R : (J ⥤ SSet.{0}) ⥤ (J ⥤ SSet.{0})) (η : 𝟭 _ ⟶ R), ∀ Y,
      (SimplicialPresheaf.injectiveCofibrations J (η.app Y) ∧
        SimplicialPresheaf.localWeakEquivalences S (η.app Y)) ∧
      SimplicialPresheaf.localFibrations S (terminal.from (R.obj Y)) := by
  let G := genSum (gen0 J) (genS s)
  refine ⟨RR G, RRη G, fun Y => ⟨⟨fun j => ?_, fun Z' hZ' => ?_⟩, ?_⟩⟩
  · change Mono ((ηC G Y).app j)
    have : ∀ Δ, Mono (((ηC G Y).app j).app Δ) := fun Δ =>
      (mono_iff_injective _).2 (ηC_inj G Y (j, Δ))
    exact NatTrans.mono_of_mono_app _
  · have hrlp : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι
        (preS (ηC G Y) Z') := by
      intro n
      refine lift_of_ext (ηC G Y) (ηC_inj G Y) _ (ext_cur_range (Rη G (unc Y)) _ (zLLP _ ?_))
      rintro (a | a)
      · exact bridge _ hZ'.1 (box_hwe_left _ _ (good_gen0 a))
      · exact ext_of_local (s a.1) hZ'.1 (hZ'.2 (s a.1) (h1 a.1)) _ _
    refine hwe_of_rlp _ ?_
    rintro _ _ _ ⟨n⟩
    exact hrlp n
  · have hInj : InjFib (cur (RObj G (unc Y))) :=
      injFib_of_ext (fun a => RObj_ext G _ (Sum.inl a))
    refine fib_of_local ⟨hInj, fun A B f hf => ?_⟩
    obtain ⟨a, ha⟩ := h2 f hf
    have key : ∀ g : Arrow (J ⥤ SSet.{0}), g = Arrow.mk (s a) →
        hwe (preS g.hom (cur (RObj G (unc Y)))) := by
      rintro g rfl
      exact local_of_ext (s a) hInj (fun n =>
        Ext.target_iso (uncCur _).symm _ (RObj_ext G _ (Sum.inr (a, n))))
    exact key (Arrow.mk f) ha

end Final
end GivenExampleProof
namespace GivenExampleProof
open CategoryTheory Simplicial MonoidalCategory Opposite SSet Limits

section Small

universe v u

variable {C : Type u} [Category.{v} C]

lemma small_ofHoms {ι : Type*} [Small.{0} ι] {A B : ι → C} (f : ∀ i, A i ⟶ B i) :
    Small.{0} {g : Arrow C // (MorphismProperty.ofHoms f) g.hom} :=
  small_of_surjective (f := fun i : ι => (⟨Arrow.mk (f i), ⟨i⟩⟩ :
    {g : Arrow C // (MorphismProperty.ofHoms f) g.hom})) (by
    rintro ⟨⟨l, r, g⟩, hg⟩
    cases hg with
    | mk i => exact ⟨i, rfl⟩)

lemma small_sup (W₁ W₂ : MorphismProperty C) [Small.{0} {g : Arrow C // W₁ g.hom}]
    [Small.{0} {g : Arrow C // W₂ g.hom}] : Small.{0} {g : Arrow C // (W₁ ⊔ W₂) g.hom} :=
  small_of_surjective (f := (Sum.elim (fun x => ⟨x.1, Or.inl x.2⟩) (fun x => ⟨x.1, Or.inr x.2⟩) :
    {g : Arrow C // W₁ g.hom} ⊕ {g : Arrow C // W₂ g.hom} →
      {g : Arrow C // (W₁ ⊔ W₂) g.hom})) (by
    rintro ⟨g, hg | hg⟩
    · exact ⟨Sum.inl ⟨g, hg⟩, rfl⟩
    · exact ⟨Sum.inr ⟨g, hg⟩, rfl⟩)

lemma small_iSup {ι : Type} (W : ι → MorphismProperty C)
    [∀ i, Small.{0} {g : Arrow C // (W i) g.hom}] :
    Small.{0} {g : Arrow C // (⨆ i, W i) g.hom} :=
  small_of_surjective (f := (fun x => ⟨x.2.1, (MorphismProperty.iSup_iff _ _).2 ⟨x.1, x.2.2⟩⟩ :
    (Σ i, {g : Arrow C // (W i) g.hom}) → {g : Arrow C // (⨆ i, W i) g.hom})) (by
    rintro ⟨g, hg⟩
    obtain ⟨i, hi⟩ := (MorphismProperty.iSup_iff _ _).1 hg
    exact ⟨⟨i, g, hi⟩, rfl⟩)

end Small

section SmallS

attribute [local instance] small_ofHoms small_sup small_iSup

end SmallS

end GivenExampleProof

end Given_02e04457
