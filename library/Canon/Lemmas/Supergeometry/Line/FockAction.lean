import Canon.Lemmas.Supergeometry.Fock.TopForms
import Canon.Lemmas.Supergeometry.Line.FockModule
import Canon.Lemmas.Supergeometry.Line.InsertionClosed

/-!
# Fock spaces as Fock modules

The Fock space of the components of a bordism is its Fock module if the ends of the components act
as the spinors on the two objects do.

## Main results

* `Supermanifold.LineBordism.isFockModule_of_act`
-/

open TopologicalSpace Module
open CliffordAlgebra (ι)

noncomputable section

universe u

namespace Supermanifold

variable {S : Supermanifold.{u}}

/-- A subspace of the Clifford algebra of an object that contains the unit and is preserved by the
multiplications by spinors is everything. -/
theorem LineObject.IsCliffordAlgebra.eq_top {Y : LineObject S} {A : Type u} [AddCommGroup A]
    [Module ℝ A] {m : A →ₗ[ℝ] A →ₗ[ℝ] A} {e : A} {j : Y.Spinor →ₗ[ℝ] A}
    (h : Y.IsCliffordAlgebra m e j) {N : Submodule ℝ A} (he : e ∈ N)
    (hj : ∀ a, ∀ x ∈ N, m (j a) x ∈ N) : N = ⊤ := by
  obtain ⟨Q, φ, -, rfl, hm, hι⟩ := h
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨x, rfl⟩ := φ.surjective x
  induction x using CliffordAlgebra.left_induction with
  | algebraMap t =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    exact N.smul_mem t he
  | add x y hx hy => exact map_add φ x y ▸ add_mem hx hy
  | ι_mul x a hx => exact hm _ _ ▸ hι a ▸ hj a _ hx

namespace LineBordism

section Doubled

variable {A₀ A₁ W : Type*} [AddCommGroup A₀] [Module ℝ A₀] [AddCommGroup A₁] [Module ℝ A₁]
  [AddCommGroup W] [Module ℝ W]

/-- The actions of two algebras on a bimodule, as anticommuting operators on two copies of it. -/
def doubled (σ : ℝ) (l : A₁ →ₗ[ℝ] W →ₗ[ℝ] W) (r : W →ₗ[ℝ] A₀ →ₗ[ℝ] W) :
    A₁ × A₀ →ₗ[ℝ] Module.End ℝ (W × W) where
  toFun p := ((l p.1 - σ • r.flip p.2) ∘ₗ .snd ℝ W W).prod ((l p.1 + σ • r.flip p.2) ∘ₗ .fst ℝ W W)
  map_add' p q := LinearMap.ext fun x => by
    refine Prod.ext ?_ ?_ <;> simp <;> abel
  map_smul' c p := LinearMap.ext fun x => by
    refine Prod.ext ?_ ?_ <;> simp [smul_sub, smul_comm σ c]

theorem doubled_apply (σ : ℝ) (l : A₁ →ₗ[ℝ] W →ₗ[ℝ] W) (r : W →ₗ[ℝ] A₀ →ₗ[ℝ] W) (a : A₁) (b : A₀)
    (x : W × W) :
    doubled σ l r (a, b) x = (l a x.2 - σ • r x.2 b, l a x.1 + σ • r x.1 b) :=
  rfl

theorem doubled_doubled {σ : ℝ} (hσ : σ * σ = 1) {l : A₁ →ₗ[ℝ] W →ₗ[ℝ] W} {r : W →ₗ[ℝ] A₀ →ₗ[ℝ] W}
    (hlr : ∀ a x b, l a (r x b) = r (l a x) b) {a : A₁} {b : A₀} {s t : ℝ}
    (hl : ∀ x, l a (l a x) = s • x) (hr : ∀ x, r (r x b) b = t • x) (x : W × W) :
    doubled σ l r (a, b) (doubled σ l r (a, b) x) = (s - t) • x := by
  have h (x : W) : σ • σ • x = x := by rw [smul_smul, hσ, one_smul]
  refine Prod.ext ?_ ?_ <;> simp [doubled_apply, hlr, hl, hr, smul_sub, h] <;> module

end Doubled

variable {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁} {A₀ A₁ V W : Type u} [AddCommGroup A₀]
  [Module ℝ A₀] [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
  [Module ℝ W] {m₀ : A₀ →ₗ[ℝ] A₀ →ₗ[ℝ] A₀} {e₀ : A₀} {j₀ : Y₀.Spinor →ₗ[ℝ] A₀}
  {m₁ : A₁ →ₗ[ℝ] A₁ →ₗ[ℝ] A₁} {e₁ : A₁} {j₁ : Y₁.Spinor →ₗ[ℝ] A₁} {l : A₁ →ₗ[ℝ] V →ₗ[ℝ] V}
  {r : V →ₗ[ℝ] A₀ →ₗ[ℝ] V} {l' : A₁ →ₗ[ℝ] W →ₗ[ℝ] W} {r' : W →ₗ[ℝ] A₀ →ₗ[ℝ] W}

namespace IsBimodule

variable (hb : IsBimodule m₀ e₀ m₁ e₁ l r)

include hb

theorem left_left {a : A₁} {s : ℝ} (h : m₁ a a = s • e₁) (x : V) : l a (l a x) = s • x := by
  rw [← hb.2.1, h, map_smul, LinearMap.smul_apply, (hb.1 x).1]

theorem right_right {a : A₀} {s : ℝ} (h : m₀ a a = s • e₀) (x : V) : r (r x a) a = s • x := by
  rw [← hb.2.2.1, h, map_smul, (hb.1 x).2]

variable (hb' : IsBimodule m₀ e₀ m₁ e₁ l' r') {L : V →ₗ[ℝ] W}

include hb'

/-- A linear map that commutes with the left action of spinors commutes with that of the Clifford
algebra. -/
theorem map_left (h₁ : Y₁.IsCliffordAlgebra m₁ e₁ j₁)
    (hL : ∀ a x, L (l (j₁ a) x) = l' (j₁ a) (L x)) (a x) : L (l a x) = l' a (L x) := by
  have := h₁.eq_top (N := LinearMap.eqLocus (l.compr₂ L) ((LinearMap.lcomp ℝ W L) ∘ₗ l'))
    (LinearMap.ext fun x => (congrArg L (hb.1 x).1).trans (hb'.1 (L x)).1.symm) fun a b h =>
      LinearMap.ext fun x => (congrArg L (hb.2.1 (j₁ a) b x)).trans ((hL a _).trans
        ((congrArg (l' (j₁ a)) (LinearMap.congr_fun h x)).trans (hb'.2.1 (j₁ a) b (L x)).symm))
  exact LinearMap.congr_fun (Submodule.eq_top_iff'.1 this a) x

/-- The same for the right action. -/
theorem map_right (h₀ : Y₀.IsCliffordAlgebra m₀ e₀ j₀)
    (hL : ∀ x a, L (r x (j₀ a)) = r' (L x) (j₀ a)) (x a) : L (r x a) = r' (L x) a := by
  have := h₀.eq_top (N := LinearMap.eqLocus (r.flip.compr₂ L) ((LinearMap.lcomp ℝ W L) ∘ₗ r'.flip))
    (LinearMap.ext fun x => (congrArg L (hb.1 x).2).trans (hb'.1 (L x)).2.symm) fun a b h =>
      LinearMap.ext fun x => (congrArg L (hb.2.2.1 x (j₀ a) b)).trans
        ((LinearMap.congr_fun h _).trans ((congrArg (r' · b) (hL x a)).trans
          (hb'.2.2.1 (L x) (j₀ a) b).symm))
  exact LinearMap.congr_fun (Submodule.eq_top_iff'.1 this a) x

end IsBimodule

open Fock

variable {X E : Type*} [InvolutiveNeg X] [InvolutiveNeg E] {x : E → X} {τ : E → ℝ} {h : IsEnds x τ}
  {C : (Y₁.Spinor × Y₀.Spinor) ≃ₗ[ℝ] Chain E}

section

variable {Φ : Space x ≃ₗ[ℝ] V} (hΦ : ∀ a z,
  Φ (h.act (C a) z) = l (j₁ a.1) (Φ z) + r (Φ (Space.parity x z)) (j₀ a.2))

include hΦ

theorem sub_eq_pair (hb : IsBimodule m₀ e₀ m₁ e₁ l r) {a : Y₁.Spinor × Y₀.Spinor} {s t : ℝ}
    (hs : m₁ (j₁ a.1) (j₁ a.1) = s • e₁) (ht : m₀ (j₀ a.2) (j₀ a.2) = t • e₀) {z : Space x}
    (hz : z ≠ 0) : s - t = -(h.pair (C a)).2 (h.pair (C a)).1 := by
  have key := congrArg Φ (h.act_self (C a) z)
  rw [hΦ, h.parity_act, map_neg, hΦ, hΦ, Space.parity_parity, map_smul] at key
  refine smul_left_injective ℝ ((map_ne_zero_iff Φ Φ.injective).2 hz) (Eq.trans ?_ key)
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, hb.left_left hs,
    hb.right_right ht, hb.2.2.2]
  module

end

variable [Finite E] {k : ℕ} {ξ : Fin k → X} {b : Basis (Fin k) ℝ (vanishing x)}
  (hb : ∀ f i, b.repr f i = f.1 (.of (ξ i)))

include hb

/-- A vacuum of another bimodule is the image of the vacuum under a linear map of the Fock space to
two copies of this bimodule. -/
theorem exists_map_doubled (hW : IsBimodule m₀ e₀ m₁ e₁ l' r')
    (hq : ∀ a : Y₁.Spinor × Y₀.Spinor, ∃ s t : ℝ, m₁ (j₁ a.1) (j₁ a.1) = s • e₁ ∧
      m₀ (j₀ a.2) (j₀ a.2) = t • e₀ ∧ s - t = -(h.pair (C a)).2 (h.pair (C a)).1) {w : W}
    (hw : ∀ a, (h.pair (C a)).1 = 0 → l' (j₁ a.1) w + (-1 : ℝ) ^ k • r' w (j₀ a.2) = 0) :
    ∃ F : Space x →ₗ[ℝ] W × W, F (vacuum x ξ) = (w, 0) ∧
      ∀ a z, F (h.act (C a) z) = doubled ((-1) ^ k) l' r' (j₁ a.1, j₀ a.2) (F z) := by
  let a := doubled ((-1) ^ k) l' r' ∘ₗ j₁.prodMap j₀ ∘ₗ C.symm.toLinearMap
  have ha p : a (C p) = doubled ((-1) ^ k) l' r' (j₁ p.1, j₀ p.2) :=
    congrArg (fun p => doubled ((-1) ^ k) l' r' (j₁.prodMap j₀ p)) (C.symm_apply_apply p)
  have key := h.exists_linearMap hb (W := W × W) (w := (w, 0)) (a := a) (fun u y => ?_)
    fun u hu => ?_
  · obtain ⟨F, hF, hF'⟩ := key
    exact ⟨F, hF, fun p z => (hF' _ z).trans (LinearMap.congr_fun (ha p) _)⟩
  · obtain ⟨p, rfl⟩ := C.surjective u
    obtain ⟨s, t, hs, ht, hst⟩ := hq p
    rw [ha, ← hst]
    exact doubled_doubled (by rw [← pow_add, Even.neg_one_pow ⟨k, rfl⟩]) hW.2.2.2 (hW.left_left hs)
      (hW.right_right ht) y
  · obtain ⟨p, rfl⟩ := C.surjective u
    rw [ha, doubled_apply, hw p hu, map_zero, map_zero, LinearMap.zero_apply, smul_zero, sub_zero]
    rfl

/-- This map takes the grading of the Fock space to that of the two copies. -/
theorem map_parity_of_doubled {w : W} {F : Space x →ₗ[ℝ] W × W} (hF : F (vacuum x ξ) = (w, 0))
    (hF' : ∀ a z, F (h.act (C a) z) = doubled ((-1) ^ k) l' r' (j₁ a.1, j₀ a.2) (F z))
    (z : Space x) : F (Space.parity x z) = (-1 : ℝ) ^ k • ((F z).1, -(F z).2) := by
  have hN := h.eq_top_of_act hb (N := LinearMap.eqLocus (F ∘ₗ Space.parity x)
    ((-1 : ℝ) ^ k • (LinearMap.fst ℝ W W).prod (-.snd ℝ W W) ∘ₗ F)) ?_ fun u z hz => ?_
  · exact Submodule.eq_top_iff'.1 hN z
  · refine (congrArg F (parity_vacuum x ξ)).trans ((map_smul F _ _).trans ?_)
    simp [hF]
  · obtain ⟨a, rfl⟩ := C.surjective u
    have hz : F (Space.parity x z) = (-1 : ℝ) ^ k • ((F z).1, -(F z).2) := hz
    refine (congrArg F (h.parity_act _ z)).trans ((map_neg F _).trans ?_)
    refine (congrArg Neg.neg (hF' a _)).trans ?_
    change _ = (-1 : ℝ) ^ k • ((F (h.act (C a) z)).1, -(F (h.act (C a) z)).2)
    rw [hF', hz, map_smul, doubled_apply, doubled_apply, ← smul_neg]
    refine congrArg ((-1 : ℝ) ^ k • ·) (Prod.ext ?_ ?_) <;> (simp; try abel)

variable {Φ : Space x ≃ₗ[ℝ] V} (hΦ : ∀ a z,
  Φ (h.act (C a) z) = l (j₁ a.1) (Φ z) + r (Φ (Space.parity x z)) (j₀ a.2))

include hΦ

omit [Finite E] hb in
/-- The sum of its two components is a map of bimodules. -/
theorem exists_bimodule_map (h₀ : Y₀.IsCliffordAlgebra m₀ e₀ j₀)
    (h₁ : Y₁.IsCliffordAlgebra m₁ e₁ j₁) (hV : IsBimodule m₀ e₀ m₁ e₁ l r)
    (hW : IsBimodule m₀ e₀ m₁ e₁ l' r') {F : Space x →ₗ[ℝ] W × W} (hF : ∀ a z, F (h.act (C a) z) =
      doubled ((-1) ^ k) l' r' (j₁ a.1, j₀ a.2) (F z))
    (hp : ∀ z, F (Space.parity x z) = (-1 : ℝ) ^ k • ((F z).1, -(F z).2)) :
    ∃ L : V →ₗ[ℝ] W, (∀ a x, L (l a x) = l' a (L x)) ∧ (∀ x a, L (r x a) = r' (L x) a) ∧
      ∀ z, L (Φ z) = (F z).1 + (F z).2 := by
  have hσ (w : W) : (-1 : ℝ) ^ k • (-1 : ℝ) ^ k • w = w := by
    rw [smul_smul, ← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_smul]
  let L : V →ₗ[ℝ] W := (.fst ℝ W W + .snd ℝ W W) ∘ₗ F ∘ₗ Φ.symm.toLinearMap
  have hL z : L (Φ z) = (F z).1 + (F z).2 :=
    congrArg (fun z => (F z).1 + (F z).2) (Φ.symm_apply_apply z)
  refine ⟨L, hV.map_left hW h₁ fun a z => ?_, hV.map_right hW h₀ fun z a => ?_, hL⟩
  · obtain ⟨z, rfl⟩ := Φ.surjective z
    have e := hΦ (a, 0) z
    rw [map_zero, map_zero, add_zero] at e
    rw [← e, hL, hL, hF, doubled_apply]
    simp only [map_zero, smul_zero, sub_zero, add_zero, map_add]
    exact add_comm _ _
  · obtain ⟨z, rfl⟩ := Φ.surjective z
    have e := hΦ (0, a) (Space.parity x z)
    rw [map_zero, map_zero, LinearMap.zero_apply, zero_add, Space.parity_parity] at e
    rw [← e, hL, hL, hF, doubled_apply, hp]
    simp only [map_zero, LinearMap.zero_apply, Prod.smul_mk, map_smul, LinearMap.smul_apply,
      map_neg, LinearMap.neg_apply, smul_neg, hσ, map_add, LinearMap.add_apply]
    module

/-- Maps of bimodules are equal if they agree on the vacuum. -/
theorem eq_of_map_vacuum {L L' : V →ₗ[ℝ] W}
    (hL : (∀ a x, L (l a x) = l' a (L x)) ∧ ∀ x a, L (r x a) = r' (L x) a)
    (hL' : (∀ a x, L' (l a x) = l' a (L' x)) ∧ ∀ x a, L' (r x a) = r' (L' x) a)
    (hv : L (Φ (vacuum x ξ)) = L' (Φ (vacuum x ξ))) : L = L' := by
  let N := LinearMap.eqLocus (L ∘ₗ Φ.toLinearMap) (L' ∘ₗ Φ.toLinearMap)
  have hN := h.eq_top_of_act hb (N := N ⊓ N.comap (Space.parity x)) ⟨hv, ?_⟩ fun u z hz => ?_
  · refine LinearMap.ext fun v => ?_
    obtain ⟨z, rfl⟩ := Φ.surjective v
    exact (Submodule.eq_top_iff'.1 hN z).1
  · exact Submodule.mem_comap.2 (parity_vacuum x ξ ▸ N.smul_mem _ hv)
  · obtain ⟨a, rfl⟩ := C.surjective u
    have key {z : Space x} (h₁ : z ∈ N) (h₂ : Space.parity x z ∈ N) : h.act (C a) z ∈ N := by
      have h₁ : L (Φ z) = L' (Φ z) := h₁
      have h₂ : L (Φ (Space.parity x z)) = L' (Φ (Space.parity x z)) := h₂
      change L (Φ (h.act (C a) z)) = L' (Φ (h.act (C a) z))
      rw [hΦ, map_add, map_add, hL.1, hL.2, hL'.1, hL'.2, h₁, h₂]
    refine ⟨key hz.1 hz.2, Submodule.mem_comap.2 ?_⟩
    exact (h.parity_act _ z).symm ▸ neg_mem (key hz.2 ((Space.parity_parity z).symm ▸ hz.1))

theorem isFockModule_of_basis (h₀ : Y₀.IsCliffordAlgebra m₀ e₀ j₀)
    (h₁ : Y₁.IsCliffordAlgebra m₁ e₁ j₁) (hV : IsBimodule m₀ e₀ m₁ e₁ l r)
    (hB : ∀ a₁ a₀, B.IsBoundaryValue a₁ a₀ ↔ (h.pair (C (a₁, -a₀))).1 = 0)
    (e : B.closedSpinors ≃ₗ[ℝ] vanishing x) {v : (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] V}
    (hv : ∀ d, v d = d (e.symm ∘ b) • Φ (vacuum x ξ)) :
    B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v := by
  let θ := (b.map e.symm).formEquiv
  have hθ d : v d = θ d • Φ (vacuum x ξ) := hv d
  have hσ : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by rw [← pow_add, Even.neg_one_pow ⟨k, rfl⟩]
  refine ⟨h₀, h₁, ?_, hV, fun d a₁ a₀ ha => ?_, fun {W} _ _ l' r' hW v' hv' => ?_⟩
  · rw [rank_eq_card_basis (b.map e.symm), Fintype.card_fin]
  · have key := congrArg Φ (h.act_vacuum hb ((hB a₁ a₀).1 ha))
    rw [hΦ, parity_vacuum, map_zero, map_neg, map_neg, add_neg_eq_zero, map_smul, map_smul,
      LinearMap.smul_apply] at key
    rw [hθ, map_smul, key, map_smul, LinearMap.smul_apply, smul_comm, Pieces.neg_one_pow_zsmul]
  · have hq (a : Y₁.Spinor × Y₀.Spinor) : ∃ s t : ℝ, m₁ (j₁ a.1) (j₁ a.1) = s • e₁ ∧
        m₀ (j₀ a.2) (j₀ a.2) = t • e₀ ∧ s - t = -(h.pair (C a)).2 (h.pair (C a)).1 := by
      obtain ⟨Q₀, -, hQ₀, -⟩ := id h₀
      obtain ⟨Q₁, -, hQ₁, -⟩ := id h₁
      exact ⟨_, _, h₁.mul_self hQ₁ a.1, h₀.mul_self hQ₀ a.2, sub_eq_pair hΦ hV
        (h₁.mul_self hQ₁ a.1) (h₀.mul_self hQ₀ a.2) (vacuum_ne_zero hb)⟩
    have hF := exists_map_doubled hb hW hq (w := v' (θ.symm 1)) fun a ha => by
      have ha := hv' (θ.symm 1) a.1 (-a.2) ((hB _ _).2 ((neg_neg a.2).symm ▸ ha))
      rw [ha, map_neg, map_neg, Pieces.neg_one_pow_zsmul, smul_neg, neg_add_cancel]
    obtain ⟨F, hF, hF'⟩ := hF
    have hL := exists_bimodule_map hΦ h₀ h₁ hV hW hF' (map_parity_of_doubled hb hF hF')
    obtain ⟨L, hL, hL', hL''⟩ := hL
    refine ⟨L, ⟨hL, hL', fun d => ?_⟩, fun L' h' => ?_⟩
    · rw [hθ, map_smul, hL'', hF, add_zero, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
      exact congrArg v' (θ.symm_apply_apply d)
    · refine eq_of_map_vacuum hb hΦ ⟨h'.1, h'.2.1⟩ ⟨hL, hL'⟩ ?_
      have := h'.2.2 (θ.symm 1)
      rw [hL'', hF, add_zero, ← this, hθ, θ.apply_symm_apply, one_smul]

omit hb hΦ in
/-- A Fock space on which the ends act as the spinors of the two objects is the Fock module, with
the vacua of top forms. -/
theorem isFockModule_of_act {A : Fock.Pieces.{u}}
    {C : (Y₁.Spinor × Y₀.Spinor) ≃ₗ[ℝ] Chain A.End} {Φ : A.Space ≃ₗ[ℝ] V}
    (hΦ : ∀ a z, Φ (A.isEnds.act (C a) z) = l (j₁ a.1) (Φ z) + r (Φ (A.parity z)) (j₀ a.2))
    (h₀ : Y₀.IsCliffordAlgebra m₀ e₀ j₀) (h₁ : Y₁.IsCliffordAlgebra m₁ e₁ j₁)
    (hV : IsBimodule m₀ e₀ m₁ e₁ l r)
    (hB : ∀ a₁ a₀, B.IsBoundaryValue a₁ a₀ ↔ (A.isEnds.pair (C (a₁, -a₀))).1 = 0)
    (e : B.closedSpinors ≃ₗ[ℝ] vanishing A.piece) (hk : Module.rank ℝ B.closedSpinors = k) :
    B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r (Φ.toLinearMap ∘ₗ Pieces.ofForm e hk) := by
  obtain ⟨ξ, b, hξ⟩ := exists_basis_coord (W := vanishing A.piece)
    (fun ξ : A.Piece => LinearMap.applyₗ (.of ξ) ∘ₗ (vanishing A.piece).subtype)
    (fun f hf => Subtype.ext (Fock.Chain.hom_ext hf))
    (e.finrank_eq.symm.trans (finrank_eq_of_rank_eq hk))
  have hb f i : b.repr f i = f.1 (.of (ξ i)) := LinearMap.congr_fun (hξ i) f
  refine isFockModule_of_basis hb hΦ h₀ h₁ hV hB e fun d => ?_
  rw [LinearMap.comp_apply, Pieces.ofForm_eq_smul (b := e.symm ∘ b) (c := fun i => .of (ξ i)), map_smul]
  · rfl
  · intro i j
    rw [Function.comp_apply, e.apply_symm_apply, ← hb, b.repr_self, Finsupp.single_apply,
      Matrix.one_apply]

end LineBordism

end Supermanifold

end
