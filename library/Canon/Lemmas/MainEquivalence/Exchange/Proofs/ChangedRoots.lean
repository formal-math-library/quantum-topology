import Canon.Lemmas.MainEquivalence.Exchange.Proofs.PointedCoefficients
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.PolynomialLoops
import Canon.Lemmas.MainEquivalence.Exchange.TwoPoints
import Canon.Lemmas.MainEquivalence.Hecke.ChangedMaps

/-!
# Square roots at bundles changed at two points

The loops of a Whittaker orbit at a rational point change a bundle, and a loop at a moving point `y`
off the rational one changes the result.  Changes at different points commute, so the loops of the
orbit make the last bundle of the one that the loop at `y` makes of the first.  Near each point of
the base it has a square root.

## Main definitions and results

* `SatakeTheory.MainEquivalence.HasChangedRoots`: square roots at bundles changed at two points.
* `SatakeTheory.MainEquivalence.exists_isChangedBy`: modifications as changes by loops.
* `SatakeTheory.MainEquivalence.exists_hasChangedRoots`: **changes at different points commute.**
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra

namespace SatakeTheory.MainEquivalence

section Loops

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Loops over a further algebra. -/
theorem loopGroupPresheaf_map_comp {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (φ : B ⟶ C)
    (g : LoopGroup k H A) : (loopGroupPresheaf k H).map (f ≫ φ) g =
      (loopGroupPresheaf k H).map φ ((loopGroupPresheaf k H).map f g) := by
  rw [Functor.map_comp]
  rfl

variable [IsAlgClosed k] [Algebra.FinitePresentation k H] {V : X.left.Opens} {s : Γ(X.left, V)}
  {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s} {P P' Q Q' : BunPoint X (hopfGroup k H)}
  {x : testScheme P.algebra ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {σ : PointSection P x}

/-- **Modifications with the class of a loop are changes by the loop**, also after maps of both
bundles. -/
theorem exists_isChangedBy (u : P ⟶ P') [IsIso u.map] (q : Q ⟶ Q') {τ : P.algebra ⟶ Q.algebra}
    {M : Modification Q.algebra (fun _ : PUnit.{u + 1} => x) P.torsor} (hM : M.map = τ.hom)
    (hM' : M.source = Q.torsor) {B : CommAlgCat.{u} k} {a : B ⟶ Q.algebra} {g : LoopGroup k H B}
    (hg : σ.modificationClass (fun _ => rfl) hV hs hx M =
      (torsorGrassmannian (hopfGroup k H)).map a (loopTorsorClass k H B g))
    {x' : testScheme P'.algebra ⟶ X} (hx' : x' = testHom u.map ≫ x) (hV' : ⊤ ≤ x'.left ⁻¹ᵁ V) :
    ∃ ψ : P'.algebra ⟶ Q'.algebra, u.map ≫ ψ = τ ≫ q.map ∧ IsChangedBy hV hs hV' (σ.map u hx') ψ
      ((loopGroupPresheaf k H).map (a ≫ q.map) g) := by
  refine ⟨inv u.map ≫ τ ≫ q.map, IsIso.hom_inv_id_assoc _ _, ?_⟩
  have h : IsChangedBy hV hs hx σ τ ((loopGroupPresheaf k H).map a g) :=
    ⟨M, hM, hM', hg.trans (map_loopTorsorClass k H a g)⟩
  exact loopGroupPresheaf_map_comp a q.map g ▸ h.map u q hx' hV' (IsIso.hom_inv_id_assoc _ _)

end Loops

/-- A root at a bundle that a loop makes of another one lies over each of its glueings. -/
theorem RegluedRoot.exists_hom {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
    {L : StackLine (bunStack X (hopfGroup k H))} {C : DiscCover X} {P : OffPoint (hopfGroup k H) C}
    {B A : CommAlgCat.{u} k} {j : P.algebra ⟶ B} {f : B ⟶ A}
    {g g' : C.meet.obj (.op A) ⟶ hopfGroup k H} (c : RegluedRoot L (P.push j) f g) (h : g' = g)
    (E : Glueing ((P.push (j ≫ f)).move g')) :
    ∃ u : E.toBun ⟶ (squareRootGerbeProj L).obj c.point, u.map = c.hom.map := by
  subst h
  let μ : P.push (j ≫ f) ⟶ (P.push j).push f :=
    OffPoint.factor (P.toPush (j ≫ f)) (P.toPush j ≫ (P.push j).toPush f) (𝟙 _)
      (Category.comp_id (j ≫ f)).symm
  exact ⟨E.hom c.glueing (OffPoint.moveHom μ ((congrArg (· ≫ _) (C.meet.map_id _)).trans
    (Category.id_comp _))) ≫ c.hom, Category.id_comp _⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  (ht : IsUniformizerAt x t) {ι : Type u} {Λ₁ Λ₂ : Type*} [AddCommGroup Λ₁] [AddCommGroup Λ₂]
  (D : CellDatum k H ι Λ₁ Λ₂) (β : D.P.Base) (m : ι → ℤ)

/-- A square root over the coordinates of an orbit, with a section on the disc at a moving point,
**has changed roots** if each loop over a smooth algebra `B` over the base changes its bundle there
into one that the loops of the orbit make of another bundle, with a square root, after a
homomorphism `l` from `B` to a smooth algebra whose spectrum reaches a given point `p` of the
spectrum of `B`.  The homomorphism `l` itself need not be smooth or flat, so this is a condition at
each point and not on a neighbourhood. -/
def HasChangedRoots {S : CommAlgCat.{u} k} {z : SquareRootPoint L}
    (h : CommAlgCat.of k (MvPolynomial (D.OrbitIndex β m 0) S) ⟶ z.point.algebra)
    {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
    {y : testScheme z.point.algebra ⟶ X} (hy : ⊤ ≤ y.left ⁻¹ᵁ V) (σ : PointSection z.point y) :
    Prop :=
  ∀ {B : CommAlgCat.{u} k} [Algebra.Smooth k B] (j : S ⟶ B) (g : LoopGroup k H B)
    (p : PrimeSpectrum B), ∃ (P : OffPoint (hopfGroup k H) (pointCover ht))
      (_ : Algebra.Smooth k P.algebra) (l : B ⟶ P.algebra)
      (w : RegluedRoot L P (toOrbit D β m 0 P.algebra)
        (loopSection k H _ (D.orbitLoop β m 0 P.algebra)))
      (i : CommAlgCat.of k (MvPolynomial (D.OrbitIndex β m 0) P.algebra) ≅ w.point.point.algebra)
      (ψ : z.point.algebra ⟶ w.point.point.algebra), i.hom = w.hom.map ∧
        p ∈ Set.range (PrimeSpectrum.comap l.hom.toRingHom) ∧
          h ≫ ψ = mapPolynomial _ (j ≫ l) ≫ i.hom ∧
            IsChangedBy hV hs hy σ (Q := w.point.point) ψ
              ((loopGroupPresheaf k H).map ((l ≫ toOrbit D β m 0 P.algebra) ≫ i.hom) g)

variable {ht}

/-- **Square roots at bundles changed at two points**: the loops of an orbit at a rational point and
those at a moving point off it commute. -/
theorem exists_hasChangedRoots {P : OffPoint (hopfGroup k H) (pointCover ht)}
    {y : testScheme P.algebra ⟶ X} (hy : ratPointImage x ∉ Set.range y.left) (E₀ : Glueing P)
    (σ : PointSection E₀.toBun y) {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
    (hs : IsCoordinate X.hom s) (hyV : ⊤ ≤ y.left ⁻¹ᵁ V)
    (Q : Glueing ((P.push (toOrbit D β m 0 P.algebra)).move
      (loopSection k H _ (D.orbitLoop β m 0 P.algebra)))) {z : SquareRootPoint L}
    (h : Q.toBun ⟶ z.point) [IsIso h.map] {x₀ : testScheme z.point.algebra ⟶ X}
    (hx₀ : x₀ = testHom h.map ≫ testHom (toOrbit D β m 0 P.algebra) ≫ y)
    (hx₀V : ⊤ ≤ x₀.left ⁻¹ᵁ V) :
    ∃ σ₀ : PointSection z.point x₀, HasChangedRoots ht D β m h.map hV hs hx₀V σ₀ := by
  let f := toOrbit D β m 0 P.algebra
  have hyV' : ⊤ ≤ (testHom f ≫ y).left ⁻¹ᵁ V := fun _ _ => hyV trivial
  obtain ⟨σ', hσ'⟩ := exists_modification_glueing E₀ hy σ f _ Q hV hs hyV hyV'
  refine ⟨σ'.map h hx₀, fun {B} _ j g p => ?_⟩
  obtain ⟨T', q, hq, hD⟩ := hσ' j (loopTorsorClass k H B g)
  let P' : OffPoint (hopfGroup k H) (pointCover ht) := ⟨B, T', q, hq⟩
  have hP' : Algebra.Smooth k P'.algebra := ‹Algebra.Smooth k B›
  obtain ⟨C, hC, l, hp, hw⟩ := exists_regluedRoot_of_polynomials (L := L) P'
    (loopSection k H _ (D.orbitLoop β m 0 P'.algebra)) p
  let A' := CommAlgCat.of k (MvPolynomial (D.OrbitIndex β m 0) C)
  let o : C ⟶ A' := toOrbit D β m 0 C
  have hg {S : CommAlgCat.{u} k} (i : S ⟶ C) :
      (pointCover ht).meet.map (mapPolynomial (D.OrbitIndex β m 0) i).op ≫
        loopSection k H _ (D.orbitLoop β m 0 S) = loopSection k H _ (D.orbitLoop β m 0 C) :=
    (puncturedDiscOverMap_loopSection k H (mapPolynomial _ i) _).trans (congrArg
      (loopSection k H A') (D.map_orbitLoop_eq β m 0 fun t => MvPolynomial.map_X _ t))
  obtain ⟨w⟩ : Nonempty (RegluedRoot L (P'.push l) o (loopSection k H _ (D.orbitLoop β m 0 C))) :=
    hg l ▸ hw
  let τ := mapPolynomial (D.OrbitIndex β m 0) (j ≫ l)
  have hτ : f ≫ τ = (j ≫ l) ≫ o := CommAlgCat.hom_ext (AlgHom.ext fun r => MvPolynomial.map_C _ _)
  obtain ⟨E, M, hM₁, hM₂, hM₃⟩ := hD (l ≫ o) τ ((Category.assoc _ _ _).symm.trans hτ.symm)
  obtain ⟨u, hu⟩ := w.exists_hom (hg (j ≫ l)) E
  let R₀ : BunPoint X (hopfGroup k H) :=
    ⟨CommAlgCat.of k (MvPolynomial (D.OrbitIndex β m 0) P.algebra), Q.torsor⟩
  let R : BunPoint X (hopfGroup k H) := ⟨A', E.torsor⟩
  let h' : R₀ ⟶ z.point := h
  let u' : R ⟶ w.point.point := u
  have hi : IsIso h'.map := ‹IsIso h.map›
  let σ₁ : PointSection R₀ (testHom f ≫ y) := σ'
  let M₁ : Modification R.algebra (fun _ : PUnit.{u + 1} => testHom f ≫ y) R₀.torsor := M
  have h₃ : σ₁.modificationClass (fun _ => rfl) hV hs hyV' M₁ =
      (torsorGrassmannian (hopfGroup k H)).map (l ≫ o) (loopTorsorClass k H B g) := hM₃
  obtain ⟨ψ, hψ, hch⟩ := exists_isChangedBy (M := M₁) h' u' (τ := τ) hM₁ hM₂ h₃ hx₀ hx₀V
  let i : A' ⟶ w.point.point.algebra := w.hom.map
  have hi₀ : IsIso i := w.isIso
  have hu₁ : u'.map = i := hu
  rw [hu₁] at hψ hch
  exact ⟨P'.push l, hC, l, w, @asIso _ _ _ _ i hi₀, ψ, rfl, hp, hψ, hch⟩

end SatakeTheory.MainEquivalence
