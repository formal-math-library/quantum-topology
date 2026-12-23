/-
A comparison of two modular functors on standard spheres gives one on the surfaces of rank zero.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SourceTransport
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Transport
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Glueing

/-!
# Standard spheres decide in genus zero

A comparison of two modular functors on the standard spheres, natural and compatible with the
glueing of two of them to one, gives a comparison on the surfaces of rank zero.

## Main results

* `FarTopology.ConformalBlocks.SphereComparison`: a comparison on the standard spheres.
* `FarTopology.ConformalBlocks.SphereComparison.exists_isComparisonOn`: it gives one on the
  surfaces of rank zero.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface AlgebraicTopology
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type}

/-- A standard sphere has rank zero. -/
theorem hasRankLE_standardSphere (n : ℕ) : HasRankLE 0 (standardSphere n) := by
  intro x
  have : Subsingleton (singularCohomologyB ℤ (standardSphere n).surface.carrier ℤ 1) :=
    subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
  simp [Module.finrank_zero_of_subsingleton]

/-- A standard sphere is connected. -/
theorem connectedSpace_standardSphere (n : ℕ) :
    ConnectedSpace (standardSphere n).surface.carrier :=
  isConnected_iff_connectedSpace.1
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)

/-- Diffeomorphic standard spheres have the same number of points. -/
theorem eq_of_markedDiffeo_standardSphere {S : MarkedSurface} {m n : ℕ}
    (f : Morphism.MarkedDiffeo S (standardSphere m))
    (g : Morphism.MarkedDiffeo S (standardSphere n)) : m = n := by
  let h : Morphism.MarkedDiffeo (standardSphere m) (standardSphere n) :=
    ⟨f.1.symm.trans g.1, f.2.symm.trans g.2⟩
  let e : (standardSphere m).points ≃ (standardSphere n).points :=
    Equiv.subtypeEquiv h.1.toEquiv fun x => (h.2.apply_mem_points_iff x).symm
  simpa using Fintype.card_congr
    ((standardNumbering m).trans (e.trans (standardNumbering n).symm))

variable [LabelSet Λ] [Finite Λ]

/-- A comparison of two modular functors on the standard spheres: isomorphisms natural in their
morphisms and compatible with the glueing of two standard spheres to one. -/
structure SphereComparison (V W : BordismB.ModularFunctor Λ) where
  /-- The isomorphisms. -/
  app {n : ℕ} (l : Fin n → Λ) : V.standardSpace l ≃ₗ[ℂ] W.standardSpace l
  /-- The isomorphisms commute with the morphisms. -/
  app_map {n : ℕ} {l l' : Fin n → Λ} (f : standardLabeled l ⟶ standardLabeled l')
    (x : V.standardSpace l) : app l' (V.map f x) = W.map f (app l x)
  /-- The isomorphisms commute with the glueing of two standard spheres to one. -/
  app_glue {m n k : ℕ} {p q : ((standardSphere m).union (standardSphere n)).points}
    {c : Module.RaySpace (TangentSpace (𝓡 2)
        (p : ((standardSphere m).union (standardSphere n)).surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2)
        (q : ((standardSphere m).union (standardSphere n)).surface.carrier))}
    (G : ((standardSphere m).union (standardSphere n)).Glueing p q c (standardSphere k))
    (l : Fin k → Λ) (μ : Λ) (l₁ : Fin m → Λ) (l₂ : Fin n → Λ)
    (ι : Labeled.mk _ (G.label (standardLabeled l).label μ) ⟶
      (standardLabeled l₁).sum (standardLabeled l₂))
    (hι : ι.toMorphism = Morphism.id ((standardSphere m).union (standardSphere n)))
    (x : V.standardSpace l) :
    W.unionIso _ _ (W.map ι (W.glueIso G (standardLabeled l).label (app l x) μ)) =
      TensorProduct.map (app l₁).toLinearMap (app l₂).toLinearMap
        (V.unionIso _ _ (V.map ι (V.glueIso G (standardLabeled l).label x μ)))

variable {V W : BordismB.ModularFunctor Λ}

open Classical in
/-- The map which a comparison on standard spheres gives to a surface isomorphic to one of them;
zero on the others. -/
def SphereComparison.extend (J : SphereComparison V W) (A : Labeled Λ) :
    V.obj A →ₗ[ℂ] W.obj A :=
  if h : ∃ (n : ℕ) (l : Fin n → Λ), Nonempty (A ⟶ standardLabeled l) then
    (LinearEquiv.ofBijective (W.map h.choose_spec.choose_spec.some).hom.hom
        (bijective_map W _)).symm.toLinearMap ∘ₗ
      (J.app h.choose_spec.choose).toLinearMap ∘ₗ
        (V.map h.choose_spec.choose_spec.some).hom.hom
  else 0

/-- Every morphism to a standard sphere carries the extended map to the given one. -/
theorem SphereComparison.map_extend (J : SphereComparison V W) {A : Labeled Λ} {n : ℕ}
    {l : Fin n → Λ} (f : A ⟶ standardLabeled l) (x : V.obj A) :
    W.map f (J.extend A x) = J.app l (V.map f x) := by
  have h : ∃ (n : ℕ) (l : Fin n → Λ), Nonempty (A ⟶ standardLabeled l) := ⟨n, l, ⟨f⟩⟩
  have key : ∀ {m : ℕ} {l' : Fin m → Λ} (g : A ⟶ standardLabeled l'), W.map f
      ((LinearEquiv.ofBijective (W.map g).hom.hom (bijective_map W g)).symm
        (J.app l' (V.map g x))) = J.app l (V.map f x) := by
    intro m l' g
    obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
    obtain ⟨ψ, hψ⟩ := Quot.exists_rep g.toMorphism.isotopyClass
    obtain rfl := eq_of_markedDiffeo_standardSphere ψ φ
    have := isIso_labeledHom g
    have hgf : g ≫ inv g ≫ f = f := IsIso.hom_inv_id_assoc g f
    conv_lhs => rw [← hgf, map_comp_apply]
    conv_rhs => rw [← hgf, map_comp_apply]
    refine Eq.trans (congrArg _ ?_) (J.app_map (inv g ≫ f) _).symm
    exact (LinearEquiv.ofBijective (W.map g).hom.hom (bijective_map W g)).apply_symm_apply _
  rw [SphereComparison.extend, dif_pos h]
  exact key _

/-- On a standard sphere the extended map is the given one. -/
theorem SphereComparison.extend_standardLabeled (J : SphereComparison V W) {n : ℕ}
    (l : Fin n → Λ) : J.extend (standardLabeled l) = (J.app l).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  have h := J.map_extend (𝟙 (standardLabeled l)) x
  simp only [W.map_id, V.map_id] at h
  exact h

section Rank

variable
  (hsphere : ∀ {Y : MarkedSurface}, ConnectedSpace Y.surface.carrier → HasRankLE 0 Y →
    ∀ (n : ℕ) (e : Fin n ≃ Y.points), ∃ f : Morphism.MarkedDiffeo Y (standardSphere n),
      ∀ j, f.1 (e j) = (standardNumbering n j).1)

omit [LabelSet Λ] [Finite Λ] in
include hsphere in
/-- A connected surface of rank zero is isomorphic to a standard sphere. -/
theorem exists_hom_standardLabeled (A : Labeled Λ)
    (hA : ConnectedSpace A.toMarkedSurface.surface.carrier)
    (h0 : HasRankLE 0 A.toMarkedSurface) :
    ∃ (n : ℕ) (l : Fin n → Λ), Nonempty (A ⟶ standardLabeled l) := by
  classical
  obtain ⟨f, hf⟩ := hsphere hA h0 _ (Fintype.equivFin A.toMarkedSurface.points).symm
  refine ⟨_, A.label ∘ (Fintype.equivFin A.toMarkedSurface.points).symm,
    ⟨⟨⟨Quot.mk _ f, 0⟩, Morphism.preservesLabels_of_mk f rfl fun x => ?_⟩⟩⟩
  obtain ⟨j, rfl⟩ := (Fintype.equivFin A.toMarkedSurface.points).symm.surjective x
  show A.label ((Fintype.equivFin A.toMarkedSurface.points).symm _) = A.label _
  refine congrArg A.label (congrArg _ ?_)
  exact (Equiv.symm_apply_eq _).2 (Subtype.ext (hf j))

variable
  (hcut : ∀ {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))},
    S.Glueing p q c S' → ConnectedSpace S.surface.carrier → ¬ HasRankLE 0 S')
  (hpair : ∀ {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))},
    S.Glueing p q c S' → ConnectedSpace S'.surface.carrier → ¬ ConnectedSpace S.surface.carrier →
      ∃ A B : MarkedSurface, ConnectedSpace A.surface.carrier ∧
        ConnectedSpace B.surface.carrier ∧ Nonempty (Morphism.MarkedDiffeo S (A.union B)))
  (hpart : ∀ {k : ℕ} {A B : MarkedSurface},
    HasRankLE k (A.union B) → HasRankLE k A ∧ HasRankLE k B)
  (hdiffeo : ∀ {S T : MarkedSurface},
    Morphism.MarkedDiffeo S T → ∀ k, HasRankLE k S ↔ HasRankLE k T)
  (hextend : ∀ (k : ℕ) (I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A),
    (∀ A : Labeled Λ, ConnectedSpace A.toMarkedSurface.surface.carrier →
      HasRankLE k A.toMarkedSurface → Function.Bijective (I A)) →
    (∀ (A B : Labeled Λ) (f : A ⟶ B), ConnectedSpace A.toMarkedSurface.surface.carrier →
      HasRankLE k A.toMarkedSurface → ∀ x, I B (V.map f x) = W.map f (I A x)) →
    ∃ J : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A,
      (∀ A : Labeled Λ, ConnectedSpace A.toMarkedSurface.surface.carrier →
        HasRankLE k A.toMarkedSurface → J A = I A) ∧
      (∀ A B : Labeled Λ, HasRankLE k A.toMarkedSurface → HasRankLE k B.toMarkedSurface → ∀ x,
        W.unionIso A B (J (A.sum B) x) = TensorProduct.map (J A) (J B) (V.unionIso A B x)) ∧
      (∀ A : Labeled Λ, HasRankLE k A.toMarkedSurface → Function.Bijective (J A)) ∧
      (∀ (A B : Labeled Λ) (f : A ⟶ B), HasRankLE k A.toMarkedSurface →
        ∀ x, J B (V.map f x) = W.map f (J A x)) ∧
      ∀ j : ℕ, (∀ {S S' : MarkedSurface} {p q : S.points}
          {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
            Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
          (G : S.Glueing p q c S') (l : S'.points → Λ), ConnectedSpace S'.surface.carrier →
          HasRankLE j S → HasRankLE k S' → J (Labeled.mk S' l) = glueTransport V W J G l) →
        ∀ {S S' : MarkedSurface} {p q : S.points}
          {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
            Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
          (G : S.Glueing p q c S') (l : S'.points → Λ),
          HasRankLE j S → HasRankLE k S' → J (Labeled.mk S' l) = glueTransport V W J G l)

include hsphere hcut hpair hpart hdiffeo hextend in
/-- **Standard spheres decide in genus zero.** -/
theorem SphereComparison.exists_isComparisonOn (J : SphereComparison V W) :
    ∃ I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A, IsComparisonOn V W (HasRankLE 0) I := by
  classical
  have hbij : ∀ A : Labeled Λ, ConnectedSpace A.toMarkedSurface.surface.carrier →
      HasRankLE 0 A.toMarkedSurface → Function.Bijective (J.extend A) := by
    intro A hc h0
    obtain ⟨n, l, ⟨f⟩⟩ := exists_hom_standardLabeled hsphere A hc h0
    refine ((bijective_map W f).of_comp_iff' (J.extend A)).1 ?_
    have e : ⇑(W.map f) ∘ ⇑(J.extend A) = fun x => J.app l (V.map f x) :=
      funext (J.map_extend f)
    exact e ▸ (J.app l).bijective.comp (bijective_map V f)
  have hnat : ∀ (A B : Labeled Λ) (f : A ⟶ B),
      ConnectedSpace A.toMarkedSurface.surface.carrier → HasRankLE 0 A.toMarkedSurface →
      ∀ x, J.extend B (V.map f x) = W.map f (J.extend A x) := by
    intro A B f hc h0 x
    obtain ⟨φ, -⟩ := Quot.exists_rep f.toMorphism.isotopyClass
    obtain ⟨n, l, ⟨g⟩⟩ := exists_hom_standardLabeled hsphere B
      (φ.1.surjective.connectedSpace φ.1.continuous) ((hdiffeo φ 0).1 h0)
    refine (bijective_map W g).injective ?_
    rw [J.map_extend, ← map_comp_apply, ← map_comp_apply, J.map_extend]
  obtain ⟨I, hIJ, hIu, hIb, hIn, hIg⟩ := hextend 0 J.extend hbij hnat
  refine ⟨I, hIb, fun A B f hA _ => hIn A B f hA, hIu, fun G l hS hS' => ?_⟩
  refine @hIg 0 (fun {S S'} {p q} {c} G l hc hS hS' => ?_) _ _ _ _ _ G l hS hS'
  obtain ⟨A, B, hcA, hcB, ⟨φ⟩⟩ := hpair G hc fun h => hcut G h hS'
  obtain ⟨h0A, h0B⟩ := hpart ((hdiffeo φ 0).1 hS)
  obtain ⟨a, -⟩ := hsphere hcA h0A _ (Fintype.equivFin A.points).symm
  obtain ⟨b, -⟩ := hsphere hcB h0B _ (Fintype.equivFin B.points).symm
  obtain ⟨f', -⟩ := hsphere hc hS' _ (Fintype.equivFin S'.points).symm
  have : ∀ n, Subsingleton (singularCohomologyB ℤ (standardSphere n).surface.carrier ℤ 1) :=
    fun n => subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
  obtain ⟨G₁, hG₁⟩ := StandardSpheres.exists_glueing_of_markedDiffeo G f'
  let ψ : Morphism.MarkedDiffeo S _ := φ.trans (a.sum b)
  obtain ⟨p₂, q₂, c₂, G₂, hp, hq, hG₂⟩ := exists_glueing_of_source_markedDiffeo G₁ ψ
  let lk := pushLabel f' l ∘ standardNumbering (Fintype.card S'.points)
  let F' : Labeled.mk S' l ⟶ standardLabeled lk :=
    ⟨⟨Quot.mk _ f', 0⟩, Morphism.preservesLabels_of_mk f' rfl fun x => by
      show lk _ = l x
      refine Eq.trans (congrArg (pushLabel f' l)
        ((standardNumbering (Fintype.card S'.points)).apply_symm_apply _)) ?_
      exact pushLabel_apply f' l x⟩
  have hF : G.IsGluedMorphism G₂ ⟨Quot.mk _ ψ, 0⟩ F'.toMorphism :=
    ⟨rfl, ψ, f', rfl, rfl, hp, hq, fun y _ => by rw [hG₂, hG₁]⟩
  refine LinearMap.ext fun x => (bijective_map W F').injective ?_
  refine Eq.trans ?_ (glueTransport_natural I G G₂ F' _ hF (fun _ _ g => hIn _ _ g hS) x)
  refine (hIn (Labeled.mk S' l) (standardLabeled lk) F' hS' x).symm.trans ?_
  change I (standardLabeled lk) (V.map F' x) =
    glueTransport V W I G₂ (standardLabeled lk).label (V.map F' x)
  rw [hIJ (standardLabeled lk) (connectedSpace_standardSphere _) (hasRankLE_standardSphere _),
    J.extend_standardLabeled]
  generalize V.map F' x = y
  refine (W.glueIso G₂ (standardLabeled lk).label).injective (DFinsupp.ext fun μ => ?_)
  refine Eq.trans ?_ (glueIso_glueTransport_apply I G₂ (standardLabeled lk).label y μ).symm
  let l₁ : Fin (Fintype.card A.points) → Λ := fun j =>
    G₂.label (standardLabeled lk).label μ (sumInl _ _ (standardNumbering _ j))
  let l₂ : Fin (Fintype.card B.points) → Λ := fun j =>
    G₂.label (standardLabeled lk).label μ (sumInr _ _ (standardNumbering _ j))
  let ι : Labeled.mk _ (G₂.label (standardLabeled lk).label μ) ⟶
      (standardLabeled l₁).sum (standardLabeled l₂) :=
    ⟨Morphism.id _, Morphism.preservesLabels_of_mk
      ⟨Diffeomorph.refl (𝓡 2) _ ∞, Morphism.isMarkedDiffeo_refl _⟩ rfl (by
        rintro ⟨x | x, h⟩
        · exact congrArg (fun z => G₂.label (standardLabeled lk).label μ (sumInl _ _ z))
            ((standardNumbering _).apply_symm_apply _)
        · exact congrArg (fun z => G₂.label (standardLabeled lk).label μ (sumInr _ _ z))
            ((standardNumbering _).apply_symm_apply _))⟩
  refine (bijective_map W ι).injective ((W.unionIso _ _).injective ?_)
  refine (J.app_glue G₂ lk μ l₁ l₂ ι rfl y).trans ?_
  rw [← hIn _ _ ι ((hdiffeo ψ 0).1 hS),
    hIu (standardLabeled l₁) (standardLabeled l₂) (hasRankLE_standardSphere _)
      (hasRankLE_standardSphere _),
    hIJ (standardLabeled l₁) (connectedSpace_standardSphere _) (hasRankLE_standardSphere _),
    hIJ (standardLabeled l₂) (connectedSpace_standardSphere _) (hasRankLE_standardSphere _),
    J.extend_standardLabeled, J.extend_standardLabeled]
  rfl

end Rank

end FarTopology.ConformalBlocks
