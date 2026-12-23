import Canon.Lemmas.MainEquivalence.RootRatio.ScalarLaws
import Canon.Lemmas.MainEquivalence.RootRatio.TwistedShrink

/-!
# Scalars of maps of determinant lines and smaller lattices

Frames modulo a lattice and a basis of the lattice modulo a smaller one give frames modulo the
smaller lattice, and maps of the values of a determinant line have the same scalar in these frames.

## Main results

* `MainEquivalence.RootRatio.IsFrameScalar.shrink`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace Module
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open _root_.DetCohomology _root_.DetCohomology.Inclusion
open HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C S : Over (Spec (CommRingCat.of k))} [IsAffine S.left] [IsSeparated C.hom]
  [(C ⊗ S).left.IsSeparated] {c : DiscSquare H (C ⊗ S)} {U₀ U₁ : C.left.affineOpens}
  {g : Γ(C.left, U₀.1 ⊓ U₁.1)} (T : DiscTwist c g) {E F : c.Side} {V : FDComod.{u, u} k H}
  {M M₂ M' M₂' : ℕ} {W : S.left.affineOpens} (hcov : U₀.1 ⊔ U₁.1 = ⊤) (h : M ≤ M₂)
  {hF : E.IsLattice F V M M'} {hF₂ : E.IsLattice F V M₂ M₂'} {m p : ℕ}
  {β : Basis (Fin p) Γ(S.left, W.1) (ClassModule c E F V M W)}
  {δ : Basis (Fin (m + p)) Γ(S.left, W.1) (ClassModule c E F V M₂ W)}
  {n : Fin m → Γ(E.Q.associatedBundle V, (discBase c W).1)}
  {n' : Fin m → Γ(F.Q.associatedBundle V, (discBase c W).1)}
  (hp : ∀ i, (n i, n' i) ∈ partners E.d F.d V (discBase c W).1)
  (hδ : ∀ i, δ (Fin.castAdd p i) = classMk c E F V M₂ W (n' i))
  (hδβ : ∀ j, classFactor E F V W h (δ (Fin.natAdd m j)) = β j)

include hp hδ hδβ in
/-- **The map of determinant lines for the smaller lattice** is that for the larger one followed by
one that does not depend on the bundle. -/
theorem classLine_shrink
    {γ : Basis (Fin m) Γ(S.left, W.1) (LinearMap.ker (classFactor E E V W h))}
    (hγ : ∀ i, (γ i : ClassModule c E E V M₂ W) = classMk c E E V M₂ W (n i)) (ω) :
    classLine (twistedClasses T hcov hF₂) δ ω =
      classLine (shrinkClasses T hcov h (isLattice_self E V M) (isLattice_self E V M₂)) γ
        (classLine (twistedClasses T hcov hF) β ω) := by
  refine (exists_shrinkEquiv (W := W) T hcov h hF hF₂).elim fun ε hε => ?_
  have hδ' : ∀ i, δ (Fin.castAdd p i) = (γ.map ε i : ClassModule c E F V M₂ W) := fun i => by
    rw [hδ, Basis.map_apply, hε.2 (n i) (n' i) (γ i) (hp i) (hγ i)]
  refine (classLine_tower (twistedClasses T hcov hF) β (twistedClasses T hcov hF₂)
    (twistedInclusion₀_twistedShrink T hcov h hF hF₂)
    (twistedInclusion₁_twistedShrink T hcov h hF hF₂) (twistedClass_classFactor hcov hF hF₂ h)
    (γ.map ε) δ hδ' hδβ ω).trans ?_
  exact classLine_congr
    (shrinkClasses T hcov h (isLattice_self E V M) (isLattice_self E V M₂)) γ
    (shrinkClasses T hcov h hF hF₂) ε hε.1 (classLine (twistedClasses T hcov hF) β ω)

section Frames

variable {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {R : CommAlgCat.{u} k}
  {c : DiscSquare H (X ⊗ testScheme R)} {E F G : c.Side} {M M₁ M₁' M₂ M₂' N : ℕ}
  {U₀ U₁ : X.left.affineOpens} {g : Γ(X.left, U₀.1 ⊓ U₁.1)} {T : DiscTwist c g}
  {hcov : U₀.1 ⊔ U₁.1 = ⊤} {hF : E.IsLattice F V M M₁} {hG : E.IsLattice G V M M₁'}
  {hF₂ : E.IsLattice F V N M₂} {hG₂ : E.IsLattice G V N M₂'}
  {L : StackLine (bunStack X (hopfGroup k H))} {ev : TwistedEval V g L} {m p q : ℕ}
  {v : Fin p → SideSections F V} {u : Fin q → SideSections G V} {e : Fin m → SideSections E V}
  {w : Fin m → SideSections F V} {z : Fin m → SideSections G V}
  {a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)} {t : R}

omit [IsSeparated X.hom] in
/-- The classes of frames for the smaller lattice. -/
theorem IsClassBasis.append (h : M ≤ N) {W : (testScheme R).left.affineOpens}
    {β : Basis (Fin p) Γ((testScheme R).left, W.1) (ClassModule c E F V M W)}
    {δ : Basis (Fin (m + p)) Γ((testScheme R).left, W.1) (ClassModule c E F V N W)}
    (hβ : IsClassBasis E M v β) (hδ : IsClassBasis E N (Fin.append w v) δ) :
    (∀ i, δ (Fin.castAdd p i) = frameClass E N W (w i)) ∧
      ∀ j, classFactor E F V W h (δ (Fin.natAdd m j)) = β j :=
  ⟨fun i => (hδ _).trans (congrArg _ (Fin.append_left w v i)), fun j =>
    (congrArg _ ((hδ _).trans (congrArg _ (Fin.append_right w v j)))).trans (hβ j).symm⟩

/-- **Frames for a smaller lattice**, completed by the same sections between the two lattices, have
the same scalars. -/
theorem IsFrameScalar.shrink (h : M ≤ N)
    (he : ∀ i, e i ∈ E.image E V M (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩))
    (hw : ∀ i, (e i, w i) ∈ partners E.d F.d V
      (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩).1)
    (hz : ∀ i, (e i, z i) ∈ partners E.d G.d V
      (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩).1)
    (hv : IsFrame E M v) (hu : IsFrame E M u) (hs : IsFrameScalar T hcov hF hG ev v u a t) :
    IsFrameScalar T hcov hF₂ hG₂ ev (Fin.append w v) (Fin.append z u) a t :=
  fun W δ δ' hδ hδ' => by
    obtain ⟨β, hβ⟩ := hv W
    obtain ⟨β', hβ'⟩ := hu W
    have hle : (discBase c W).1 ≤ (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩).1 :=
      discBase_mono (c := c) le_top
    have hn : ∀ i, classFactor E E V W h (classMk c E E V N W
        ((E.Q.associatedBundle V).res hle (e i))) = 0 := fun i =>
      classMk_eq_zero.2 (res_mem_discImage hle (he i))
    have hF' := hβ.append h hδ
    have hG' := hβ'.append h hδ'
    have hp := fun i => partners_res V hle (hw i)
    have hp' := fun i => partners_res V hle (hz i)
    refine (exists_shrinkBasis T hcov h (hF := hF) (hF₂ := hF₂) hp hn hF'.1 hF'.2).elim
      fun γ hγ x => ?_
    let κ := classLine (shrinkClasses T hcov h (isLattice_self E V M) (isLattice_self E V N)) γ
    have e₁ := classLine_shrink T hcov h (hF := hF) (hF₂ := hF₂) hp hF'.1 hF'.2 hγ
      (ev.eval (sidePoint F) W x)
    have e₂ := classLine_shrink T hcov h (hF := hG) (hF₂ := hG₂) hp' hG'.1 hG'.2 hγ
      (ev.eval (sidePoint G) W (a x))
    exact e₂.trans ((congrArg κ (hs W β β' hβ hβ' x)).trans
      ((map_smul κ _ _).trans (congrArg (_ • ·) e₁.symm)))

end Frames

end MainEquivalence.RootRatio

end
