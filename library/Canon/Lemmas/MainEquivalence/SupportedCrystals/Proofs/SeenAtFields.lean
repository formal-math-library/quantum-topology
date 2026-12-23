import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.FieldDetection
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.LiftedPoints

/-!
# Prestacks whose points descend to algebras of finite type

If every point of a prestack in groupoids over a reduced algebra receives a morphism from one over
an algebra of finite type, a crystal that vanishes over extensions of all points over fields is
zero.

## Main results

* `MainEquivalence.isSeenAtFields_of_exists_hom`
-/

universe u

open CategoryTheory Limits Opposite DerivedGeometry ReducedPoints SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (elementsPrestack elementsProj)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] {P : ClassicalPrestack k}

/-- If points over fields have extensions with a property, a point has such an extension along
every map to a field, and the points over that extension are found from their algebras. -/
theorem exists_field_extension {Q : P.obj → Prop}
    (hQ : ∀ a : P.obj, IsField (P.p.obj a) → ∃ b : P.obj, IsField (P.p.obj b) ∧
      Nonempty (a ⟶ b) ∧ Q b) {a : P.obj} {S : CommAlgCat.{u} k} (hS : IsField S)
    (w : P.p.obj a ⟶ S) : ∃ (b : P.obj) (_ : Q b) (L : Type u) (_ : Field L) (_ : Algebra k L)
      (g : S ⟶ CommAlgCat.of k L), ∀ {c : P.obj} (n : a ⟶ c)
        (ι : CommAlgCat.of k L ⟶ P.p.obj c), P.p.map n = w ≫ g ≫ ι → Nonempty (b ⟶ c) := by
  obtain ⟨x, μ, hμ⟩ := P.exists_lift a w
  obtain rfl := @IsHomLift.codomain_eq _ _ _ _ P.p _ _ _ _ w μ hμ
  obtain rfl : w = P.p.map μ := @IsHomLift.eq_of_isHomLift _ _ _ _ P.p _ _ w μ hμ
  obtain ⟨b, hb, ⟨ν⟩, hQb⟩ := hQ x hS
  exact ⟨b, hQb, P.p.obj b, hb.toField, inferInstanceAs (Algebra k (P.p.obj b)), P.p.map ν,
    fun n ι h => (P.existsUnique_factor (μ ≫ ν) n ι
      (((congrArg (· ≫ ι) (P.p.map_comp μ ν)).trans (Category.assoc _ _ _)).trans
        h.symm)).exists.nonempty⟩

variable [CharZero k]

/-- **A prestack is seen at fields** if its points over reduced algebras descend to algebras of
finite type. -/
theorem isSeenAtFields_of_exists_hom (h : ∀ b : P.obj, IsReduced (P.p.obj b) →
    ∃ a : P.obj, Nonempty (a ⟶ b) ∧ Algebra.FiniteType k (P.p.obj a)) : IsSeenAtFields P := by
  refine fun C hC => (LanglandsTheory.isZero_iff_forall_homologyVanishes _).2 fun y n i => ?_
  obtain ⟨a, ⟨m⟩, ha⟩ := h _ (LanglandsTheory.Kashiwara.isReduced_obj_classicalPointAt y)
  let Φ := elementsProj P (coyoneda.obj (op a))
  refine zeroOver_reached (Φ := Φ) (C := C) ?_ y ⟨⟨a, 𝟙 a⟩, ⟨m⟩⟩ n i
  -- the points under `a` have elements of a representable functor of finite type
  refine isZero_of_zeroOver (G := coyoneda.obj (op (P.p.obj a)))
    (V := {z | ∃ b : P.obj, Nonempty (b ⟶ Φ.obj z) ∧
      C.as.as ∈ LanglandsTheory.Kashiwara.zeroCrystals P {c | Nonempty (b ⟶ c)}})
    (fun A _ f => ⟨⟨f.hom.range, Algebra.map_top f.hom ▸ ha.out.map f.hom⟩,
      CommAlgCat.ofHom f.hom.rangeRestrict, rfl⟩)
    (fun z p => ⟨z, 𝟙 z, ⟨P.p.map z.2, fun L _ _ w => ?_⟩, ?_, ?_⟩) fun z hz j l => ?_
  · obtain ⟨b, hb, L', hL', hA, g, hg⟩ := exists_field_extension hC (Field.toIsField L) w
    exact ⟨L', hL', hA, g.hom, fun c f ι e => ⟨b, hg (z.2 ≫ f.1) ι
      ((P.p.map_comp _ _).trans (e.trans (Category.assoc w g ι))), hb⟩⟩
  · rw [CategoryTheory.Functor.map_id]
    exact RingHom.Smooth.id _
  · rw [CategoryTheory.Functor.map_id]
    exact ⟨p, rfl⟩
  · obtain ⟨b, ⟨g⟩, hb⟩ := hz
    exact (homologyVanishes_crystalPullback_iff Φ C z j).2 (mem_zeroCrystals_iff.1 hb _ (by
      rw [LanglandsTheory.classicalPointAt_dgPointsMap]
      exact ⟨g⟩) j) l

end MainEquivalence
