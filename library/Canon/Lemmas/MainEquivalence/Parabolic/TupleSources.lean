import Canon.Lemmas.MainEquivalence.Parabolic.SourceFamilies
import Canon.Lemmas.MainEquivalence.Reducible.BorelDegree

/-!
# Borel degrees of modifications at a tuple of points

A modification of one bundle of a family is also one of the constant family with this bundle, with
the same poles. So a modification of a bundle with a reduction to the Borel subgroup has such a
reduction, and its degrees are bounded by those of the bundle and the orders of the poles.

## Main results

* `MainEquivalence.HasPolesLE.exists_of_mapOver`: the same modification of another family.
* `MainEquivalence.HasBorelDegree.exists_source_tuple`: the degrees of a modification.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  HopfAlgebra.BorelTorus LanglandsSpectral LanglandsStatement LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor

namespace MainEquivalence

section Poles

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {L : Type u} [CommRing L] [HopfAlgebra k L] {A : Type u} [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)} {f : R →ₐ[k] A}
  {E Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {N : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}

/-- A modification at a point of the parameters is one of each family with the same fibre. -/
theorem HasPolesLE.exists_of_mapOver {g : R →ₐ[k] R} (θ : MapOver (X ◁ algHomEquivSpec g) E Q)
    (hg : f.comp g = f)
    (off : MapOver (graphsComplementι (paramTuple x f)) (Q.pullback (offToBase x f)) N) :
    ∃ off' : MapOver (graphsComplementι (paramTuple x f)) (E.pullback (offToBase x f)) N,
      ∀ {n : ℕ} {d : Fin n → Fin n → L} (_ : FDComod.IsComatrix (k := k) d) {a : I → ℤ},
        HasPolesLE a d off → HasPolesLE a d off' := by
  have hw : X ◁ algHomEquivSpec f ≫ X ◁ algHomEquivSpec g = X ◁ algHomEquivSpec f := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← algHomEquivSpec_comp, hg]
  have h₀ : offToBase x f ≫ X ◁ algHomEquivSpec g = offToBase x f := by
    rw [offToBase, Category.assoc, hw]
  have h₁ : discToBase x f ≫ X ◁ algHomEquivSpec g = discToBase x f := by
    rw [discToBase, Category.assoc, hw]
  let κ := θ.restrict (j := offToBase x f) (𝟙 _) ((Category.id_comp _).trans h₀.symm)
  refine ⟨κ.compOver off (Category.id_comp _), fun {n d} hd {a} ⟨v, ψ, hψ, hle⟩ ↦ ?_⟩
  obtain ⟨s, hs⟩ := (discRestriction x Q f).exists_hom (discRestriction x E f) (ψ := AlgHom.id k _)
    θ (by rw [algHomEquivSpec_id, Category.id_comp, h₁])
  obtain ⟨t, ht⟩ := (puncturedRestriction x Q f).exists_hom (puncturedRestriction x E f)
    (ψ := AlgHom.id k _) θ (by rw [algHomEquivSpec_id, Category.id_comp, Category.assoc, h₁])
  have hst : t.toAlgHom.comp (discToPunctured x Q f).toAlgHom =
      (discToPunctured x E f).toAlgHom.comp s.toAlgHom := by
    refine (discRestriction x Q f).point_ext ?_ (AlgHom.ext fun s ↦ ?_)
    · rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc,
        discToPunctured_point, ht, hs, ← Category.assoc, discToPunctured_point]
    · simp [AffineTorsor.Hom.map_algebraMap]
  have hκ : algHomEquivSpec t.toAlgHom ≫ complementPoint x Q f =
      complementPoint x E f ≫ κ.hom := by
    refine (Q.isPullback_pullbackFst (offToBase x f)).hom_ext ?_ ?_
    · rw [Category.assoc, complementPoint_fst, ht, Category.assoc, MapOver.restrict_hom_fst,
        ← Category.assoc, complementPoint_fst]
    · rw [Category.assoc, complementPoint_proj, Category.assoc, MapOver.restrict_hom_proj,
        Category.comp_id, complementPoint_proj, ← algHomEquivSpec_comp_assoc]
      congr 2
      exact AlgHom.ext fun s ↦ t.map_algebraMap s
  obtain ⟨W, hW⟩ := exists_map_rowsImage_eq (S := discRing (paramTuple x f)) (homAlongId t) hd
  refine ⟨v, t.comp ψ (χ := IsScalarTower.toAlgHom k _ _) fun _ ↦ rfl, ?_, fun m l h ↦ ?_⟩
  · refine (congrArg (· ≫ v.point) (algHomEquivSpec_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hψ).trans ((Category.assoc _ _ _).symm.trans ?_)))
    exact (congrArg (· ≫ off.hom) hκ).trans (Category.assoc _ _ _)
  · have := Submodule.map_mono (f := W) (hle m l h)
    rwa [Submodule.map_smul'', Submodule.map_smul'', hW (homAlongId s) hst,
      hW (homAlongId (.id v.torsor)) (ψ := ψ)
        (φ := t.comp ψ (χ := IsScalarTower.toAlgHom k _ _) fun _ ↦ rfl) rfl] at this

end Poles

variable {k L Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [CommRing L]
  [HopfAlgebra k L] [Algebra.FiniteType k L] [ConnectedSpace (PrimeSpectrum L)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {R : Type u} [CommRing R] [Algebra k R]

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver isMonHom_algHomEquivSpec

/-- **The Borel degree of a modification** at a tuple of points. -/
theorem HasBorelDegree.exists_source_tuple {I : Type u} [Fintype I] (hL : IsReductive k L)
    {P : BorelTorus k L Λ} {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
    {Q : SchemeTorsor P.ambientGroup (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    (m : Modification k x Q) {E : BunPoint X P.ambientGroup}
    {v : (⟨.of k R, Q⟩ : BunPoint X P.ambientGroup) ⟶ E} {e : E.algebra →ₐ[k] k}
    (hv : e.comp v.map.hom = m.map) {d : Λ →+ ℤ} (hd : HasBorelDegree P E d) :
    ∃ d' : Λ →+ ℤ, HasBorelDegree P ⟨.of k k, m.source⟩ d' ∧
      ∀ {n : ℕ} {c : Fin n → Fin n → L} {χ : Fin n → Λ} (_ : FDComod.IsComatrix (k := k) c)
        (_ : ∀ p q, P.torus (c p q) = if p = q then AddMonoidAlgebra.single (χ p) 1 else 0)
        {a : I → ℤ}, HasPolesLE a c m.off → ∀ p, d' (χ p) ≤ d (χ p) + ∑ i, a i := by
  -- the constant family with the given bundle
  let g : E.algebra →ₐ[k] R := (Algebra.ofId k R).comp e
  let T : SchemeTorsor P.ambientGroup (X ⊗ (Spec (.of R)).asOver (Spec (.of k))) :=
    E.torsor.pullback (X ◁ algHomEquivSpec g)
  let u : E ⟶ (⟨.of k R, T⟩ : BunPoint X P.ambientGroup) :=
    { map := CommAlgCat.ofHom g, torsor := .ofPullback E.torsor _ }
  obtain ⟨off, ho⟩ := HasPolesLE.exists_of_mapOver (f := m.map) (g := g.comp v.map.hom)
    ((MapOver.ofPullback E.torsor (X ◁ algHomEquivSpec g)).compOver v.torsor
      ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
        (congrArg (X ◁ ·) (algHomEquivSpec_comp _ _).symm)))
    (AlgHom.ext fun r ↦ (m.map.commutes _).trans (DFunLike.congr_fun hv r)) m.off
  obtain ⟨D, _, _, _, _, f, -, d', hd', hle⟩ := (hd.of_hom hL u).exists_push_source hL
    (⟨m.map, m.source, off⟩ : Modification k x T)
  obtain ⟨φ⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := k) (B := D)
  let t := (MapOver.ofPullback m.source (X ◁ algHomEquivSpec f)).lift (.idMap m.source rfl)
    (X ◁ algHomEquivSpec φ) (by
      rw [← MonoidalCategory.whiskerLeft_comp, ← algHomEquivSpec_comp,
        Subsingleton.elim (φ.comp f) (.id k k), Modification.whiskerLeft_algHomEquivSpec_id])
  let w : (⟨.of k D, m.source.pullback (X ◁ algHomEquivSpec f)⟩ : BunPoint X P.ambientGroup) ⟶
      ⟨.of k k, m.source⟩ := { map := CommAlgCat.ofHom φ, torsor := t }
  exact ⟨d', hd'.of_hom hL w, fun {n c χ} hc hχ {a} ha ↦ hle hc hχ (ho hc ha)⟩

end MainEquivalence
