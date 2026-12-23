import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.StrataDetection
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.StratumPush

/-!
# Sheaves near tuples of points for a product of targets

Sheaves on `V_{X^ι}` are sheaves on `(V × T)_{X^ι}`, by pullback along the projection, if sheaves on
products with `T` split into weights, as for the classifying stack of a torus.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `MainEquivalence.isIso_map_unit`: units in squares that keep couniversal arrows.
* `MainEquivalence.full_and_faithful_spreadMap`: the pullback is fully faithful.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

/-- **Units in a square that keeps couniversal arrows** become invertible when the functor on the
other side is fully faithful. -/
theorem isIso_map_unit {𝓐 𝓑 𝓐' 𝓑' : Type*} [Category* 𝓐] [Category* 𝓑] [Category* 𝓐'] [Category* 𝓑']
    {F : 𝓐 ⥤ 𝓑} {R : 𝓑 ⥤ 𝓐} (adj : F ⊣ R) {F' : 𝓐' ⥤ 𝓑'} [F'.Full] [F'.Faithful] {s : 𝓐 ⥤ 𝓐'}
    {t : 𝓑 ⥤ 𝓑'} {θ : F ⋙ t ≅ s ⋙ F'} {N : 𝓐} (h : KeepsCounits θ (F.obj N)) :
    IsIso (s.map (adj.unit.app N)) := by
  refine (isIso_iff_yoneda_map_bijective _).2 fun Z => ?_
  have h' := h (adj.counit.app (F.obj N)) (fun M => Eq.mp (congrArg Function.Bijective
    (funext fun y => adj.homEquiv_counit ..)) (adj.homEquiv M _).symm.bijective) Z
  refine (Function.Bijective.of_comp_iff' h' _).1 (Eq.mp (congrArg Function.Bijective
    (funext fun g => ?_)) ((θ.app N).symm.homToEquiv.bijective.comp
      (⟨F'.map_injective, F'.map_surjective⟩ : Function.Bijective fun g : Z ⟶ s.obj N => F'.map g)))
  have hn : F'.map (s.map (adj.unit.app N)) ≫ θ.inv.app (R.obj (F.obj N)) =
    θ.inv.app N ≫ t.map (F.map (adj.unit.app N)) := θ.inv.naturality (adj.unit.app N)
  have ht : t.map (F.map (adj.unit.app N)) ≫ t.map (adj.counit.app (F.obj N)) = 𝟙 _ :=
    (t.map_comp _ _).symm.trans
      ((congrArg t.map (adj.left_triangle_components N)).trans (t.map_id _))
  change F'.map g ≫ θ.inv.app N = F'.map (g ≫ s.map (adj.unit.app N)) ≫ _
  rw [Functor.map_comp, Category.assoc, reassoc_of% hn, ht]
  exact congrArg (F'.map g ≫ ·) (Category.comp_id _).symm

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback is fully faithful, with a right adjoint, when sheaves split into weights, one of them
trivial. -/
theorem isLeftAdjoint_full_faithful_of_hasWeightsAlong {Y D : Prestack k} {p : Y ⟶ D} {L : Type*}
    {c : L → SheafClasses Y} (h : HasWeightsAlong p c) {l₀ : L} (h₀ : c l₀ = 1) :
    (sheafPullback p).IsLeftAdjoint ∧ (sheafPullback p).Full ∧ (sheafPullback p).Faithful := by
  obtain ⟨i⟩ := nonempty_tensorClass_one_iso (Y := Y)
  rw [← h₀] at i
  let j : sheafPullback p ⋙ tensorClass (c l₀) ≅ sheafPullback p :=
    Functor.isoWhiskerLeft _ i ≪≫ Functor.rightUnitor _
  have := h.isSplitFamily.full l₀
  have := h.isSplitFamily.faithful l₀
  have := h.isSplitFamily.isLeftAdjoint l₀
  exact ⟨Functor.isLeftAdjoint_of_iso j, .of_iso j, .of_iso j⟩

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {V T : Prestack k} {G H : Type u} [CommRing G]
  [HopfAlgebra k G] [ConnectedSpace (PrimeSpectrum G)] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k G ⟶ (prod V T).obj}
  (hη : IsClassifyingStack k G η) (hG : HopfAlgebra.IsReductive k G)
  (hW : IsPerfectArtinStack (localSystems X (prod V T))) {η' : classifyingPoints k H ⟶ V.obj}
  (hη' : IsClassifyingStack k H η') (hH : HopfAlgebra.IsReductive k H)
  (hV : IsPerfectArtinStack (localSystems X V)) {ι : Type u} [Finite ι] [Nonempty ι]

include hη hG hW hη' hH hV in
/-- **Sheaves near tuples of points** for a target `V` are sheaves for `V × T`. -/
theorem full_and_faithful_spreadMap (hT : IsDerivedStack T.obj) {L : Type*} {c : L → SheafClasses T}
    (hc : HasWeights T c) {l₀ : L} (h₀ : c l₀ = 1) :
    (sheafPullback (spreadMap X (prod.fst V T) ι)).Full ∧
      (sheafPullback (spreadMap X (prod.fst V T) ι)).Faithful := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hp := hasCocontinuousPush_spreadMap hη hG hW hη' hH hV (prod.fst V T) (ι := ι) hm
  obtain ⟨_, ⟨a⟩, -⟩ := hp.exists_rightAdjoint
  have (N : _) : IsIso (a.unit.app N) := isIso_of_strata X _ fun κ _ φ hφ => by
    have := Fintype.ofFinite κ
    obtain ⟨_, _, _⟩ := isLeftAdjoint_full_faithful_of_hasWeightsAlong
      (hasWeightsAlong_distinctSpreadMap X hη'.2.1 hT hc κ) (l₀ := fun _ => l₀)
        (by simp [h₀, spreadClass])
    exact isIso_map_unit a (keepsCounits_spreadMap_stratum hη hG hW hη' hH hV (prod.fst _ T) hφ _)
  have : IsIso a.unit := NatIso.isIso_of_isIso_app _
  exact ⟨a.fullyFaithfulLOfIsIsoUnit.full, a.fullyFaithfulLOfIsIsoUnit.faithful⟩

end MainEquivalence
