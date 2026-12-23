import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationRestrict
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Pushforward

/-!
# Composition with a left fibration on mapping objects

Maps from the triples of a left horn into a left fibration extend to those of the simplex, over a
given map of the triples to the target.  So composition with a left fibration is a left fibration
of mapping objects over a quasicategory.

## Main results

* `SSet.ArrowRetraction.exists_extension_triples_of_horn`: the extension.
* `InfinityCat.mappingFibration.leftFibrations_postcomp`: composition.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace SSet.ArrowRetraction

variable {B T T' Z V W : SSet.{u}}

/-- Maps into a left fibration extend along a subobject into which the source contracts, towards
the start of the interval. -/
theorem exists_extension_over_contraction {M Y : SSet.{u}} {p : W ⟶ V} (hp : leftFibrations p)
    (i : M ⟶ Y) [Mono i] (h : Y ⊗ Δ[1] ⟶ Y) (h₁ : ι₁ ≫ h = 𝟙 Y) (f : Y ⟶ M)
    (hf : f ≫ i = ι₀ ≫ h) (g : M ⊗ Δ[1] ⟶ M) (hg : g ≫ i = i ▷ Δ[1] ≫ h) (π : Y ⟶ V)
    (v : M ⟶ W) (hv : v ≫ p = i ≫ π) : ∃ w : Y ⟶ W, w ≫ p = π ∧ i ≫ w = v := by
  have e₁ : ι₁ ≫ g = 𝟙 _ := by
    rw [← cancel_mono i, Category.assoc, hg, ι₁_comp_assoc, h₁, Category.comp_id, Category.id_comp]
  obtain ⟨L, hL, hLm, -⟩ := hp.exists_homotopy_lift i (h ≫ π) (g ≫ v) (f ≫ v)
    (by rw [Category.assoc, hv, reassoc_of% hg])
    (by rw [Category.assoc, hv, reassoc_of% hf])
    (by
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ v) ?_
      rw [← cancel_mono i, Category.assoc, Category.assoc, hf, hg, ι₀_comp_assoc])
  refine ⟨ι₁ ≫ L, by rw [Category.assoc, hL, reassoc_of% h₁], ?_⟩
  rw [← ι₁_comp_assoc, hLm, reassoc_of% e₁]

/-- A map into triples whose point comes from a smaller simplicial set does. -/
theorem exists_comp_arrowTriplesMap {S : SSet.{u}} (k : T' ⟶ T) {q' : T' ⟶ B} {q : T ⟶ B}
    (hk : k ≫ q = q') (z : Z ⟶ B) (a : S ⟶ arrowTriples q z) (b : S ⟶ T')
    (hb : b ≫ k = a ≫ triplePoint q z) :
    ∃ l : S ⟶ arrowTriples q' z, l ≫ arrowTriplesMap k hk z = a := by
  refine ⟨triplesLift q' z b (a ≫ tripleArrow q z) (a ≫ tripleEnd q z) ?_ ?_,
    triples_ext ?_ ?_ ?_⟩
  · rw [← hk, ← Category.assoc, hb, Category.assoc]
    exact (congrArg (a ≫ ·) (triplePoint_comp q z)).trans (Category.assoc _ _ _).symm
  · rw [Category.assoc, tripleArrow_comp, Category.assoc]
  · rw [Category.assoc, arrowTriplesMap_point, ← Category.assoc, triplesLift_point, hb]
  · rw [Category.assoc, arrowTriplesMap_arrow, triplesLift_arrow]
  · rw [Category.assoc, arrowTriplesMap_end, triplesLift_end]

/-- Maps from the triples of `C` into a left fibration extend to those of `T` when `C` is a retract
of a subobject `E` into which a simplicial set contracts. -/
theorem exists_extension_triples_of_retract [Quasicategory B] {p : W ⟶ V} (hp : leftFibrations p)
    {C E T₁ : SSet.{u}} (c : C ⟶ T) [Mono c] (e : E ⟶ T₁) [Mono e] {r : T₁ ⟶ T} {s : T ⟶ T₁}
    (hsr : s ≫ r = 𝟙 T) {r' : E ⟶ C} (hr : r' ≫ c = e ≫ r) {s' : C ⟶ E} (hs : s' ≫ e = c ≫ s)
    (D : T₁ ⊗ Δ[1] ⟶ T₁) (hD₁ : ι₁ ≫ D = 𝟙 T₁) {D₀ : T₁ ⟶ E} (hD₀ : D₀ ≫ e = ι₀ ≫ D)
    {D' : E ⊗ Δ[1] ⟶ E} (hD' : D' ≫ e = e ▷ Δ[1] ≫ D) (q : T ⟶ B) (z : Z ⟶ B)
    (v : arrowTriples q z ⟶ V) (a : arrowTriples (c ≫ q) z ⟶ W)
    (ha : a ≫ p = arrowTriplesMap c rfl z ≫ v) :
    ∃ w : arrowTriples q z ⟶ W, w ≫ p = v ∧ arrowTriplesMap c rfl z ≫ w = a := by
  obtain ⟨h, h₁, hpt, -⟩ := exists_triples_deformation (r ≫ q) z D hD₁
  let R := arrowTriplesMap r (q := q) (q' := r ≫ q) rfl z
  let J := arrowTriplesMap s (q := r ≫ q) (q' := q)
    (by rw [← Category.assoc, hsr, Category.id_comp]) z
  have hJR : J ≫ R = 𝟙 _ := (arrowTriplesMap_comp _ _ _ _ _).trans (arrowTriplesMap_id _ _ hsr _)
  let i := arrowTriplesMap e (q := r ≫ q) rfl z
  let j := arrowTriplesMap c (q := q) rfl z
  have : Mono i := mono_arrowTriplesMap _ _ _
  have : Mono j := mono_arrowTriplesMap _ _ _
  obtain ⟨f, hf⟩ : ∃ f, f ≫ i = ι₀ ≫ h := exists_comp_arrowTriplesMap _ _ _ _
    (triplePoint (r ≫ q) z ≫ D₀) (by
      rw [Category.assoc _ D₀, hD₀, Category.assoc ι₀, hpt, ι₀_comp_assoc])
  obtain ⟨g, hg⟩ : ∃ g, g ≫ i = i ▷ Δ[1] ≫ h := exists_comp_arrowTriplesMap _ _ _ _
    (triplePoint _ z ▷ Δ[1] ≫ D') (by
      rw [Category.assoc, hD', Category.assoc, hpt, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, arrowTriplesMap_point])
  obtain ⟨R', hR'⟩ : ∃ R', R' ≫ j = i ≫ R := exists_comp_arrowTriplesMap _ _ _ _
    (triplePoint _ z ≫ r') (by
      rw [Category.assoc _ r', hr, Category.assoc i, arrowTriplesMap_point, ← Category.assoc i,
        arrowTriplesMap_point, Category.assoc _ e])
  obtain ⟨J', hJ'⟩ : ∃ J', J' ≫ i = j ≫ J := exists_comp_arrowTriplesMap _ _ _ _
    (triplePoint _ z ≫ s') (by
      rw [Category.assoc _ s', hs, Category.assoc j, arrowTriplesMap_point, ← Category.assoc j,
        arrowTriplesMap_point, Category.assoc _ c])
  obtain ⟨w, hw, hwi⟩ := exists_extension_over_contraction hp i h h₁ f hf g hg (R ≫ v) (R' ≫ a)
    (by rw [Category.assoc, ha, reassoc_of% hR'])
  refine ⟨J ≫ w, by rw [Category.assoc, hw, reassoc_of% hJR], ?_⟩
  have e : J' ≫ R' = 𝟙 _ := by
    rw [← cancel_mono j, Category.assoc, hR', reassoc_of% hJ', hJR, Category.comp_id,
      Category.id_comp]
  rw [← reassoc_of% hJ', hwi, reassoc_of% e]

/-- **Maps from the triples of a left horn into a left fibration extend** to those of the simplex,
over a given map of the triples to the target. -/
theorem exists_extension_triples_of_horn [Quasicategory B] {p : W ⟶ V} (hp : leftFibrations p)
    {n : ℕ} (k : Fin (n + 2)) (hk : k < Fin.last (n + 1)) (σ : (Δ[n + 1] : SSet.{u}) ⟶ B)
    (z : Z ⟶ B) (v : arrowTriples σ z ⟶ V)
    (a : arrowTriples ((Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ σ) z ⟶ W)
    (ha : a ≫ p = arrowTriplesMap (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι rfl z ≫ v) :
    ∃ w : arrowTriples σ z ⟶ W, w ≫ p = v ∧
      arrowTriplesMap (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι rfl z ≫ w = a := by
  obtain ⟨E, r, D, hr₁, hrE, hCE, hD₁, hD₀, hDE⟩ := exists_horn_contraction.{u} k hk
  exact exists_extension_triples_of_retract hp _ E.ι hr₁
    (r' := Subcomplex.lift (E.ι ≫ r) (by
      rintro d _ ⟨y, rfl⟩
      exact hrE d y.2)) (Subcomplex.lift_ι _ _)
    (s' := Subcomplex.lift (Subcomplex.ι _ ≫ ι₁) (by
      rintro d _ ⟨y, rfl⟩
      exact hCE d y.2)) (Subcomplex.lift_ι _ _) D hD₁
    (D₀ := Subcomplex.lift (ι₀ ≫ D) hD₀) (Subcomplex.lift_ι _ _)
    (D' := Subcomplex.lift (E.ι ▷ Δ[1] ≫ D) hDE) (Subcomplex.lift_ι _ _) σ z v a ha

end SSet.ArrowRetraction

namespace InfinityCat.mappingFibration

open SSet.ArrowRetraction

variable {S : SSet.{u}} {N W V T T' : Over S}

/-- A lifting problem for composition with `f` is solved by one for `f` on maps out of triples. -/
theorem exists_lift_postcomp {f : W ⟶ V} (c : T' ⟶ T) (x : T'.left ⟶ (mappingFibration N W).left)
    (b : T ⟶ mappingFibration N V) (h : x ≫ (postcomp N f).left = c.left ≫ b.left)
    (H : ∀ a : arrowTriples T'.hom N.hom ⟶ W.left,
      a ≫ f.left = arrowTriplesMap c.left (Over.w c) N.hom ≫ adjunctMap b →
        ∃ w : arrowTriples T.hom N.hom ⟶ W.left, w ≫ f.left = adjunctMap b ∧
          arrowTriplesMap c.left (Over.w c) N.hom ≫ w = a) :
    ∃ l : T.left ⟶ (mappingFibration N W).left,
      c.left ≫ l = x ∧ l ≫ (postcomp N f).left = b.left := by
  let x' : T' ⟶ mappingFibration N W := Over.homMk x (by
    rw [← Over.w (postcomp N f), ← Category.assoc, h, Category.assoc, Over.w b, Over.w c])
  have hx : x' ≫ postcomp N f = c ≫ b := Over.OverMorphism.ext h
  obtain ⟨w, hw, hwx⟩ := H (adjunctMap x')
    ((congrArg CommaMorphism.left (adjunct_postcomp x' f)).symm.trans
      ((congrArg adjunctMap hx).trans (adjunctMap_comp c b)))
  let g : (arrowsOut N).obj T ⟶ W := Over.homMk w (by
    rw [← Over.w f, ← Category.assoc, hw]
    exact adjunctMap_hom b)
  refine ⟨(ofAdjunct g).left, ?_, ?_⟩
  · refine congrArg CommaMorphism.left (hom_ext_adjunctMap (f := c ≫ ofAdjunct g) (g := x') ?_)
    rw [adjunctMap_comp, adjunctMap_ofAdjunct]
    exact hwx
  · refine congrArg CommaMorphism.left
      (hom_ext_adjunctMap (f := ofAdjunct g ≫ postcomp N f) (g := b) ?_)
    refine (congrArg CommaMorphism.left (adjunct_postcomp (ofAdjunct g) f)).trans ?_
    exact (congrArg (· ≫ f.left) (adjunctMap_ofAdjunct g)).trans hw

/-- **Composition with a left fibration is a left fibration** on mapping objects. -/
theorem leftFibrations_postcomp [SSet.Quasicategory S] {f : W ⟶ V}
    (hf : SSet.leftFibrations f.left) : SSet.leftFibrations (postcomp N f).left := by
  rintro _ _ _ ⟨k, hk⟩
  refine ⟨fun {x b} sq ↦ ?_⟩
  rename_i n
  let C : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, k]
  let σ : (Δ[n + 1] : SSet.{u}) ⟶ S := b ≫ (mappingFibration N V).hom
  obtain ⟨l, h₁, h₂⟩ := exists_lift_postcomp (f := f) (Over.homMk C.ι rfl :
    Over.mk (C.ι ≫ σ) ⟶ Over.mk σ) x (Over.homMk b rfl) sq.w
    fun a ha ↦ exists_extension_triples_of_horn hf k hk σ N.hom _ a ha
  exact ⟨⟨⟨l, h₁, h₂⟩⟩⟩

end InfinityCat.mappingFibration

end
