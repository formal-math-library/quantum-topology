import Canon.Lemmas.Supergeometry.Line.FermionAlongIso
import Canon.Lemmas.Supergeometry.Line.FermionCut

/-!
# Fock modules in the twist of one free fermion

## Main results

* `Supermanifold.isCliffordAlgebra_fockSpinor`: over a point the algebra of an object is the Clifford
  algebra of its spinors.
* `Supermanifold.isFockModule_vacuum`: a bordism has its Fock module.
-/

open TopologicalSpace Set Module FurtherTheory
open scoped Manifold

noncomputable section

namespace Supermanifold

open LineFamily LineBordism LineBordism.Over MovingFrame

variable {S : Supermanifold.{0}} (hS : S.IsPoint)

namespace LineObject

variable {Y : LineObject S}

section

variable {n : ℤ} [Subsingleton (Fin n.natAbs)] {p : Y.core.space → Y.refl.MovingFrame n.natAbs ⊤}
  (hp : ∀ y s, ((p y).2.1 s).point.1 = Y.incl y) (s : (⊤ : Opens S.space))

include hS hp

/-- The products of frames at the points of the core are a basis of the Fock space. -/
theorem exists_basis_wedge [LinearOrder Y.core.space] :
    ∃ b : Basis (Finset Y.core.space) ℝ (Y.refl.Fock n s.1), ∀ t,
      b t = wedge (t.sort.map p) s := by
  obtain ⟨b, hb⟩ := exists_basis_product (fun f hf => Subtype.ext (funext fun a => hf a.1 a.2
    (mem_frontier_core_iff.2 (.inr (surjective_outgoing_refl Y _))))) (exists_basis_coeff hS hp s)
  let e := Y.refl.fockEquiv n s.1
  exact ⟨b.map e.symm, fun t => (b.map_apply _ t).trans ((congrArg e.symm ((hb t).trans
    (fockEquiv_wedge _ s).symm)).trans (e.symm_apply_apply _))⟩

theorem fock_wedge_map (h : IsGluing (.id Y.refl.core) (.id Y.refl.core)) {l l' : List Y.core.space}
    (hl : (l ++ l').Nodup) : h.fock n s.1 (wedge (l.map p) s) (wedge (l'.map p) s) =
      wedge ((l ++ l').map p) s := by
  have e : (l ++ l').map p = l.map p ++ l'.map p := List.map_append
  refine (h.fock_wedge (s := s) (List.forall₂_same.2 fun q _ => q.isImage_self rfl)
      (List.forall₂_same.2 fun q _ => q.isImage_self rfl) ?_).trans (congrArg (wedge · s) e.symm)
  exact e ▸ linearIndependent_map (exists_basis_coeff hS hp s) hl

end

theorem wedge_pair_add_swap {n : ℤ} {U : Opens S.space} (q r : Y.refl.MovingFrame n.natAbs U)
    (s : U) : wedge [q, r] s + wedge [r, q] s = 0 := by
  refine (map_add (Fock.Pieces.toSpace _) _ _).symm.trans ((congrArg _ ?_).trans (map_zero _))
  simp only [Fock.wedge, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact ExteriorAlgebra.ι_add_mul_swap _ _

theorem fock_wedge_self {n : ℤ} (h : IsGluing (.id Y.refl.core) (.id Y.refl.core))
    {q : Y.refl.MovingFrame n.natAbs ⊤} {y : Y.core.space} {s : (⊤ : Opens S.space)}
    (hq : (q.2.1 s).point.1 = Y.incl y) : h.fock n s.1 (wedge [q] s) (wedge [q] s) =
      -(n.sign * Y.direction ⟨Y.incl y, y, rfl⟩ : ℤ) • fockOne n Y s.1 := by
  have e : (⟨_, (core_refl Y).subset (q.2.1 s).point.2⟩ : range Y.incl) = ⟨Y.incl y, y, rfl⟩ :=
    Subtype.ext hq
  exact e ▸ h.fock_self rfl q (eventually_isSquare (q.2.1 s).2.1.2 (q.2.1 s).2.2.2)

/-- Over a point the Fock space of an object is the Clifford algebra of the spinors on its core. -/
theorem isCliffordAlgebra_fock (s : S.space) {g₁ g₂ : Germ Y.refl.core Y.refl.core}
    (h : IsGluing g₁ g₂) (e₁ : g₁ = .id _) (e₂ : g₂ = .id _) :
    Y.IsCliffordAlgebra (h.fock (-1) s) (fockOne (-1) Y s)
      (Fock.Pieces.toSpace _ ∘ₗ ExteriorAlgebra.ι ℝ ∘ₗ Y.spinorChain hS s) := by
  classical
  subst e₁ e₂
  have := Y.finite_core hS
  have := Fintype.ofFinite Y.core.space
  let : LinearOrder Y.core.space := linearOrderOfSTO WellOrderingRel
  have : Subsingleton (Fin (-1 : ℤ).natAbs) := inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨P⟩ := Y.nonempty_coreFrames hS
  let t : (⊤ : Opens S.space) := ⟨s, trivial⟩
  let x (l : List Y.core.space) : Y.refl.Fock (-1) s := wedge (l.map P.frame) t
  have h₁ (z) : h.fock (-1) s z (fockOne (-1) Y s) = z := by
    refine ((h.pieces s).copies (-1)).glue_one ?_ z
    rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) (spinMap_id _ rfl s x)
  have h₂ (a b c) : h.fock (-1) s (h.fock (-1) s a b) c = h.fock (-1) s a (h.fock (-1) s b c) :=
    (h.fock_assoc (-1) h h h (Germ.id_comp _) rfl (Germ.id_comp _).symm s c b a).symm
  have hx : Function.Bijective (Fintype.linearCombination ℝ
      fun t : Finset Y.core.space => x t.sort) := by
    obtain ⟨b, hb⟩ := exists_basis_wedge hS P.point_frame t
    have e : Fintype.linearCombination ℝ (fun t : Finset Y.core.space => x t.sort) =
        b.equivFun.symm.toLinearMap := LinearMap.ext fun c => (b.equivFun_symm_apply c).symm ▸
      Finset.sum_congr rfl fun t _ => congrArg (c t • ·) (hb t).symm
    exact e ▸ b.equivFun.symm.bijective
  obtain ⟨j, hj, h'⟩ := Y.exists_isCliffordAlgebra hS h₁ h₂ (x := x) hx
    (fun l l' => fock_wedge_map hS P.point_frame t h)
    (fun y => (fock_wedge_self h (P.point_frame y t)).trans
      (congrArg (· • fockOne (-1) Y s) (by simp)))
    (fun y z => wedge_pair_add_swap (P.frame y) (P.frame z) t)
    (fun y => ((P.frame y).2.1 t).2.1.2)
    (fun y => P.point_frame y t ▸ ((P.frame y).2.1 t).2.2.2) fun y => ((P.frame y).2.1 t).1
  let L : Fock.Chain (Y.refl.Pieces (-1) s) →ₗ[ℝ] Y.refl.Fock (-1) s :=
    Fock.Pieces.toSpace _ ∘ₗ ExteriorAlgebra.ι ℝ
  have e : j = L ∘ₗ Y.spinorChain hS s := by
    refine LinearMap.ext fun a => (h' a _ (P.isMultipleAt a · t)).trans
      (Eq.trans (Finset.sum_congr rfl fun y _ => ?_)
        ((congrArg L (P.spinorChain_eq hS a t)).trans (map_sum L _ _)).symm)
    exact (congrArg _ (congrArg (Fock.Pieces.toSpace _) (mul_one _))).trans (L.map_smul _ _).symm
  exact e ▸ hj

end LineObject

/-- The algebra of an object is the Clifford algebra of its spinors. -/
theorem isCliffordAlgebra_fockSpinor (s : S.space) {A : LineObject.ToPoint S}
    {m : Gluing (refl A) (refl A) (refl A)} (hm : m.first = .id _) :
    A.1.IsCliffordAlgebra ((((flatCliffordTwist (-1)).toLineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}).glue
      m).app ⊤) (((flatCliffordTwist (-1)).toLineTwist _ _).one A) (A.1.fockSpinor hS s) := by
  obtain rfl := Gluing.eq_reflRight hm
  have h := (LineObject.isCliffordAlgebra_fock hS s (Gluing.reflRight (refl A)).isGluing rfl
    (outgoing_refl_comp A.1)).congr ((A.1.refl.fockSystem (-1)).global hS s) fun x y =>
      (LocalSystem.Product.mul_global hS
        ((flatCliffordTwist (-1)).glue (Gluing.reflRight (refl A)).isGluing) x y).symm
  rw [flatCliffordTwist_one (-1) hS s]
  exact h

/-- A bordism has its Fock module. -/
theorem isFockModule_vacuum (s : S.space) {A₀ A₁ : LineObject.ToPoint S}
    {B : LineBordism.Over A₀ A₁} {m₀ : Gluing (refl A₀) (refl A₀) (refl A₀)}
    {m₁ : Gluing (refl A₁) (refl A₁) (refl A₁)} {l : Gluing B (refl A₁) B}
    {r : Gluing (refl A₀) B B} (h₀ : m₀.first = .id _) (h₁ : m₁.first = .id _)
    (hl : l.first = .id _) (hr : r.second = .id _) {k : ℕ}
    (hk : Module.rank ℝ B.closedSpinors = k) :
    B.IsFockModule ((((flatCliffordTwist (-1)).toLineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}).glue m₀).app ⊤)
      (((flatCliffordTwist (-1)).toLineTwist _ _).one A₀) (A₀.1.fockSpinor hS s)
      ((((flatCliffordTwist (-1)).toLineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}).glue m₁).app ⊤)
      (((flatCliffordTwist (-1)).toLineTwist _ _).one A₁) (A₁.1.fockSpinor hS s)
      ((((flatCliffordTwist (-1)).toLineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}).glue l).app ⊤)
      ((((flatCliffordTwist (-1)).toLineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}).glue r).app ⊤)
      (B.vacuum hS s hk) := by
  have hA₀ := isCliffordAlgebra_fockSpinor hS s h₀
  have hA₁ := isCliffordAlgebra_fockSpinor hS s h₁
  obtain rfl := Gluing.eq_reflRight h₀
  obtain rfl := Gluing.eq_reflRight h₁
  obtain rfl := Gluing.eq_reflRight hl
  obtain rfl := Gluing.eq_reflLeft hr
  obtain ⟨P₀⟩ := A₀.1.nonempty_coreFrames hS
  obtain ⟨P₁⟩ := A₁.1.nonempty_coreFrames hS
  have := A₀.1.finite_core hS
  have := A₁.1.finite_core hS
  have := Fintype.ofFinite A₀.1.core.space
  have := Fintype.ofFinite A₁.1.core.space
  let t : (⊤ : Opens S.space) := ⟨s, trivial⟩
  obtain ⟨C, hC, hB⟩ := exists_endEquiv (B := B.toLineBordism) (s := t) hS P₀ P₁
  let A := ((B.pieces s).copies (-1)).pieces
  refine isFockModule_of_act (A := A) (C := C) (Φ := (B.fockSystem (-1)).global hS s)
    (fun a z => ?_) hA₀ hA₁ (LineTwist.isBimodule _ B) hB (B.vanishingEquiv hS s) hk
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    (glue_spinor hS (Gluing.reflRight B).isGluing hl (P₁.targetChain_sum hS a.1 t) z)
    ((glue_spinor_right hS (Gluing.reflLeft B).isGluing hr (P₀.targetChain_sum hS a.2 t)
      (A.parity z)))).symm
  rw [hC, Fock.Space.parity_parity]
  let f := ((B.fockSystem (-1)).global hS s).toLinearMap ∘ₗ LinearMap.applyₗ z ∘ₗ A.isEnds.action
  refine (map_add f _ _).trans (congrArg₂ (f · + f ·) ?_ ?_)
  · exact Eq.symm ((map_sum _ _ _).trans (Finset.sum_congr rfl fun y _ =>
      (map_smul _ _ _).trans (congrArg _ (Fock.Bordism.targetEnds_of _ _))))
  · exact Eq.symm ((map_sum _ _ _).trans (Finset.sum_congr rfl fun y _ =>
      (map_smul _ _ _).trans (congrArg _ (Fock.Bordism.sourceEnds_of _ _))))

end Supermanifold

end
