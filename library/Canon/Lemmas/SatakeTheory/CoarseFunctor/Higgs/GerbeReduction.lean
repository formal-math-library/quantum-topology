import Canon.Lemmas.LanglandsSpectral.LS.GroupRestriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.DeformationValue
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Basic

/-!
# Covectors of the gerbe of square roots on the deformations of a reduction

A covector of the gerbe of square roots of a line on the stack of bundles comes from a covector of
the stack of bundles.  It vanishes on the deformations of a reduction if that covector does.

## Main result

* `SatakeTheory.CoarseFunctor.vanishesOnReduction_of_forall_deformationValue`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsTheory.BunPicard
open LanglandsSpectral (TorsorMapAlong)
open LanglandsStatement.PuncturedDiscData
open SatakeTheory.MainEquivalence SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'}

/-- Equivariant maps of torsors over a map of the bases restrict to inverse images. -/
theorem exists_torsorMapAlong {T Y₁ Y₂ : Over (Spec (CommRingCat.of k))} {b : Y₁ ⟶ Y₂} {c₁ : T ⟶ Y₁}
    {c₂ : T ⟶ Y₂} (hc : c₁ ≫ b = c₂) {P₁ : SchemeTorsor (hopfGroup k H') Y₁}
    {P₂ : SchemeTorsor (hopfGroup k H) Y₂} {α : P₁.tot ⟶ P₂.tot} (hα : α ≫ P₂.proj = P₁.proj ≫ b)
    (ha : P₁.act ≫ α = lift (fst _ _ ≫ α) (snd _ _ ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫ P₂.act)
    {W : SchemeTorsor (hopfGroup k H') T} {N : SchemeTorsor (hopfGroup k H) T}
    (e₁ : MapOver c₁ W P₁) (e₂ : MapOver c₂ N P₂) :
    ∃ w : TorsorMapAlong π W N, w.hom ≫ e₂.hom = e₁.hom ≫ α := by
  have h0 : (e₁.hom ≫ α) ≫ P₂.proj = W.proj ≫ c₂ := by
    rw [Category.assoc, hα, ← Category.assoc, e₁.isPullback.w, Category.assoc, hc]
  refine ⟨⟨e₂.isPullback.lift _ _ h0, e₂.isPullback.lift_snd _ _ h0, ?_⟩,
    e₂.isPullback.lift_fst _ _ h0⟩
  refine e₂.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, e₂.isPullback.lift_fst, Category.assoc, e₂.act_hom, comp_lift_assoc,
      lift_fst_assoc, lift_snd, Category.assoc, e₂.isPullback.lift_fst, reassoc_of% e₁.act_hom, ha,
      comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc]
  · rw [Category.assoc, e₂.isPullback.lift_snd, Category.assoc, N.act_proj, lift_fst_assoc,
      Category.assoc, e₂.isPullback.lift_snd, W.act_proj]

/-- **Tangent vectors are maps to the dual numbers.** -/
theorem exists_dualTangent_eq {A R : CommAlgCat.{u} k} {q : A ⟶ R} (D : tangentVectors q.hom) :
    ∃ (d : A ⟶ dual R) (hd : d ≫ dualπ R = q), dualTangent d hd = D := by
  have h1 : D.1 1 = 0 := by simpa using D.2 1 1
  refine ⟨CommAlgCat.ofHom
    { toFun := fun a => .inl (q.hom a) + .inr (D.1 a)
      map_one' := by ext <;> simp [h1]
      map_mul' := fun a b => by ext <;> simp [D.2 a b, mul_comm]
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp
      commutes' := fun a => by
        have h2 : D.1 (algebraMap k A a) = 0 := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
        ext <;> simp [h2, TrivSqZeroExt.algebraMap_eq_inl'] }, ?_, ?_⟩
  · ext a
    simp
  · refine Subtype.ext (LinearMap.ext fun a => ?_)
    simp [dualTangent]

variable {X : Over (Spec (CommRingCat.of k))} [Algebra.FiniteType k H]

/-- A covector that vanishes on the deformations of a reduction vanishes on the tangent vectors of a
family that is induced from a family of the smaller group. -/
theorem familyValue_eq_zero [IsMonHom (algHomEquivSpec (π : H →ₐ[k] H'))]
    [IsAffineHom (hopfGroup k H).hom] {A B C : CommAlgCat.{u} k}
    {P : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)}
    {η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint A P)}
    {Z : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme A)} (z : TorsorMapAlong π Z P)
    (h : ∀ {N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (dual A))}
      {W : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme (dual A))} (w : TorsorMapAlong π W N)
      (m : MapOver (X ◁ testHom (dualπ A)) Z W) (n : MapOver (X ◁ testHom (dualπ A)) P N),
      z.hom ≫ n.hom = m.hom ≫ w.hom → deformationValue η n = 0)
    {R : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme B)}
    {T : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme C)} {r : B ⟶ A} {t : C ⟶ A} {i : C ⟶ B}
    {j : B ⟶ C} (hji : j ≫ i = 𝟙 B) (ht : t = i ≫ r) (n : MapOver (X ◁ testHom r) P R)
    (m : MapOver (X ◁ testHom t) Z T)
    (I : MapOver (X ◁ testHom i) R (inducedAlong (algHomEquivSpec (π : H →ₐ[k] H')) T))
    (J : MapOver (X ◁ testHom j) (inducedAlong (algHomEquivSpec (π : H →ₐ[k] H')) T) R)
    (hIJ : I.hom ≫ J.hom = 𝟙 _)
    {θ : (inducedAlong (algHomEquivSpec (π : H →ₐ[k] H')) Z).tot ⟶ P.tot}
    (hθ : toInducedAlong _ Z ≫ θ = z.hom)
    (hm : (inducedMapOver (algHomEquivSpec (π : H →ₐ[k] H')) m).hom = θ ≫ n.hom ≫ I.hom)
    (D : tangentVectors r.hom) : familyValue η n D = 0 := by
  obtain ⟨d, hd, rfl⟩ := exists_dualTangent_eq D
  have hwd : (X ◁ testHom (dualπ A)) ≫ X ◁ testHom d = X ◁ testHom r := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← testHom_comp, hd]
  have hwi : (X ◁ testHom (dualπ A)) ≫ X ◁ testHom (i ≫ d) = X ◁ testHom t := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← testHom_comp, Category.assoc, hd, ht]
  have hwj : (X ◁ testHom (i ≫ d)) ≫ X ◁ testHom j = X ◁ testHom d := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← testHom_comp, reassoc_of% hji]
  let N : MapOver (X ◁ testHom d) _ R := .ofPullback _ _
  let W : MapOver (X ◁ testHom (i ≫ d)) _ T := .ofPullback _ _
  obtain ⟨w, hw⟩ := exists_torsorMapAlong (π := π) hwj (α := toInducedAlong _ T ≫ J.hom)
    (by rw [Category.assoc, J.isPullback.w, toInducedAlong_proj_assoc])
    (by
      rw [reassoc_of% act_toInducedAlong, J.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd,
        Category.assoc]) W N
  rw [← deformationValue_eq η (N.lift n _ hwd) d N hd (MapOver.lift_hom_fst N n _ hwd)]
  refine h w (W.lift m _ hwi) _ (N.isPullback.hom_ext ?_ ?_)
  · rw [Category.assoc, MapOver.lift_hom_fst, Category.assoc, hw, MapOver.lift_hom_fst_assoc,
      ← toInducedAlong_inducedMapOver_assoc, hm, Category.assoc, Category.assoc, hIJ,
      Category.comp_id, reassoc_of% hθ]
  · rw [Category.assoc, (N.lift n _ hwd).isPullback.w, reassoc_of% z.hom_proj, Category.assoc,
      w.hom_proj, (W.lift m _ hwi).isPullback.w]

/-- A covector of the gerbe of square roots vanishes on the deformations of a reduction if the
covector of the stack of bundles does. -/
theorem vanishesOnReduction_of_forall_deformationValue
    {L : StackLine (bunStack X (hopfGroup k H))} {y : (squareRootGerbe L).obj} {ξ : Covector y}
    {η : Covector (X := bunStack X (hopfGroup k H))
      (bunPoint (BunPoint.algebra y.point) (BunPoint.torsor y.point))}
    (hη : ∀ ⦃w : (squareRootGerbe L).obj⦄ (g : w ⟶ y)
      (D : tangentVectors ((bunStack X (hopfGroup k H)).p.map g.point).hom),
        η.toFun g.point D = ξ.toFun g D)
    {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
      (X ⊗ testScheme (BunPoint.algebra y.point))}
    (z : TorsorMapAlong π Z (BunPoint.torsor y.point))
    (h : ∀ {N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (dual (BunPoint.algebra y.point)))}
      {W : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme (dual (BunPoint.algebra y.point)))}
      (w : TorsorMapAlong π W N) (m : MapOver (X ◁ testHom (dualπ (BunPoint.algebra y.point))) Z W)
      (n : MapOver (X ◁ testHom (dualπ (BunPoint.algebra y.point))) (BunPoint.torsor y.point) N),
      z.hom ≫ n.hom = m.hom ≫ w.hom → deformationValue η n = 0) :
    VanishesOnReduction ξ π := by
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have := BorelTorus.isMonHom_algHomEquivSpec π
  let q : hopfGroup k H' ⟶ hopfGroup k H := algHomEquivSpec (π : H →ₐ[k] H')
  let A := BunPoint.algebra y.point
  have hid : X ◁ testHom (𝟙 A) = 𝟙 _ := by rw [testHom_id, MonoidalCategory.whiskerLeft_id]
  obtain ⟨θ, ⟨h1, h2, h3⟩, -⟩ := existsUnique_induced_desc q (toInducedAlong q Z)
    (toInducedAlong_proj q Z) (act_toInducedAlong q Z) (q := X ◁ testHom (𝟙 A))
    (F := BunPoint.torsor y.point) z.hom (by rw [hid, Category.comp_id, z.hom_proj]) z.act_hom
  let F := bunHopfMap X π
  let Z₀ : (bunStack X (hopfGroup k H')).obj := bunPoint A Z
  let u : y.point ⟶ F.obj Z₀ := BunPoint.Hom.mk (k := CommRingCat.of k) (A := y.point)
    (C := F.obj Z₀) (𝟙 A) ⟨θ, isPullback_of_equivariant θ h2 h3, h3⟩
  have hu : (bunStack X (hopfGroup k H)).p.IsHomLift (𝟙 A) u :=
    IsHomLift.map (bunStack X (hopfGroup k H)).p u
  have : IsIso u := by
    have := (bunStack X (hopfGroup k H)).isStronglyCocartesian_of_isHomLift (𝟙 A) u
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (bunStack X (hopfGroup k H)).p (𝟙 A) u
  have hu' : (bunStack X (hopfGroup k H)).p.IsHomLift (𝟙 A) (asIso u).hom := hu
  let pt : (fiberProduct F (squareRootGerbeProj L)).obj := ⟨Z₀, y, (asIso u).symm,
    IsHomLift.lift_id_inv (bunStack X (hopfGroup k H)).p A (asIso u)⟩
  refine ⟨pt, 𝟙 y, IsIso.id y, fun (w : FiberProductPoint F (squareRootGerbeProj L))
    (g : FiberProductPoint.Hom w pt) D => (hη _ D).symm.trans ?_⟩
  let s : BunPoint.Hom w.snd.point y.point := g.snd.point
  let i : BunPoint.Hom (F.obj w.fst) w.snd.point := w.iso.hom
  let j : BunPoint.Hom w.snd.point (F.obj w.fst) := w.iso.inv
  let t : BunPoint.Hom w.fst Z₀ := g.fst
  have hs : (g.snd ≫ 𝟙 y).point = g.snd.point := congrArg _ (Category.comp_id g.snd)
  have hD : D.1 ∈ tangentVectors s.map.hom := by
    have h4 : D.1 ∈ tangentVectors ((bunStack X (hopfGroup k H)).p.map (g.snd ≫ 𝟙 y).point).hom :=
      D.2
    rwa [hs] at h4
  have hji : j.map ≫ i.map = 𝟙 _ := congrArg BunPoint.Hom.map w.iso.inv_hom_id
  have hij : i.torsor.hom ≫ j.torsor.hom = 𝟙 _ :=
    congrArg (fun m : BunPoint.Hom _ _ => m.torsor.hom) w.iso.inv_hom_id
  have hg : F.map g.fst = (w.iso.hom ≫ g.snd.point) ≫ u := (Iso.comp_inv_eq (asIso u)).1 g.w
  have hg1 : t.map = i.map ≫ s.map :=
    (congrArg BunPoint.Hom.map hg).trans (Category.comp_id _)
  have hg2 : (inducedMapOver q t.torsor).hom = θ ≫ s.torsor.hom ≫ i.torsor.hom :=
    congrArg (fun m : BunPoint.Hom _ _ => m.torsor.hom) hg
  refine (η.toFun_congr (D' := ⟨D.1, hD⟩) hs rfl).trans ?_
  exact familyValue_eq_zero z h hji hg1 s.torsor t.torsor i.torsor j.torsor hij h1 hg2 ⟨D.1, hD⟩

end SatakeTheory.CoarseFunctor

end
