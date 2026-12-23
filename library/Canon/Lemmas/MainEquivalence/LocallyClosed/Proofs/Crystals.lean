import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.OpenPush
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals

/-!
# Crystals that vanish off a locally closed part

Let `S` and `S'` be cut out in a prestack in groupoids, with complementary loci `O` and `O'`.  The
crystals that vanish over `O` and over `S'` are those on the locally closed part `S ∩ O'`: pullback
to a cover of this part is bijective on maps between them and reaches all crystals there.  The
crystal that belongs to a crystal on the part is its direct image.

## Main results

* `SatakeTheory.MainEquivalence.bijective_map_of_rightOrthogonal`: maps into objects without maps from
  the kernel of a localisation.
* `SatakeTheory.MainEquivalence.isZero_of_zeroOver`: crystals vanish if they do over both loci.
* `SatakeTheory.MainEquivalence.bijective_hoPullback_map_inter`,
  `SatakeTheory.MainEquivalence.exists_hoPullback_iso_inter`: crystals on a locally closed part.
-/

universe u

open CategoryTheory Limits Pretriangulated Triangulated DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsTheory
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (CutOut locusPoints locusPoints_of_hom)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] [HasZeroObject C]
  [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]

/-- **Maps into an object without maps from the kernel** of a localisation are those between the
values. -/
theorem bijective_map_of_rightOrthogonal {F : C ⥤ D} {R : D ⥤ C} (adj : F ⊣ R) [R.Full]
    [R.Faithful] [F.CommShift ℤ] [F.IsTriangulated] {N : C} (hN : F.kernel.rightOrthogonal N)
    (M : C) : Function.Bijective (F.map : (M ⟶ N) → _) := by
  obtain ⟨K, v, r, hK⟩ := distinguished_cocone_triangle₁ (adj.unit.app N)
  have hFK : F.kernel K := (Triangle.isZero₁_iff_isIso₂ _ (F.map_distinguished _ hK)).2
    (inferInstanceAs (IsIso (F.map (adj.unit.app N))))
  have hFK' : F.kernel (K⟦(1 : ℤ)⟧) :=
    ((shiftFunctor D (1 : ℤ)).map_isZero hFK).of_iso ((F.commShiftIso (1 : ℤ)).app K)
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₁ _ hK (𝟙 (K⟦(1 : ℤ)⟧)) (by
    change 𝟙 _ ≫ v⟦(1 : ℤ)⟧' = 0
    rw [hN v hFK, Functor.map_zero, comp_zero])
  have hs0 : s = 0 := (adj.homEquiv _ _).symm.injective (hFK'.eq_of_src _ _)
  have h0 : IsZero (K⟦(1 : ℤ)⟧) := (IsZero.iff_id_eq_zero _).2 (hs.trans (hs0 ▸ zero_comp))
  have : IsIso (adj.unit.app N) := (Triangle.isZero₁_iff_isIso₂ _ hK).1
    (IsZero.of_full_of_faithful_of_isZero (shiftFunctor C (1 : ℤ)) _ h0)
  have h : adj.homEquiv M (F.obj N) ∘ F.map = fun f => f ≫ adj.unit.app N := funext fun f =>
    (adj.homEquiv_unit ..).trans (adj.unit.naturality f).symm
  refine ((adj.homEquiv M (F.obj N)).comp_bijective _).1 (h ▸ ⟨fun _ _ => (cancel_mono _).1,
    fun g => ⟨g ≫ inv (adj.unit.app N), by simp⟩⟩)

end

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {S O : Set X.obj}
  (h : CutOut X S O)

include h

omit [CharZero k] in
/-- The points over a cut-out locus cover it. -/
theorem coversLocus_locusPoints :
    CoversLocus (restrictPointsι X (locusPoints S) locusPoints_of_hom) S where
  mem b hb := b.property _ (𝟙 _) hb
  exists_smooth a ha hred :=
    (coversLocus_restrictPointsι _).exists_smooth a ((h.locusPoints_iff hred).2 ha) hred

omit h in
/-- Restriction to a part of the points sees the values there. -/
theorem zeroOver_locus_iff (hS : ∀ {a b : X.obj}, (a ⟶ b) → IsReduced (X.p.obj a) →
      IsReduced (X.p.obj b) → a ∈ S → b ∈ S) {Q : Set X.obj} {M : HoCrystals X} :
    ZeroOver ((restrictPointsι X (locusPoints S) locusPoints_of_hom).obj ⁻¹' Q)
      ((hoPullback (restrictPointsι X (locusPoints S) locusPoints_of_hom)).obj M) ↔
        ZeroOver (Q ∩ S) M := by
  refine zeroOver_pullback_iff.trans (forall_congr' fun y => imp_congr_left
    (and_congr_right fun _ => ?_))
  have hy := LanglandsTheory.Kashiwara.isReduced_obj_classicalPointAt y
  exact ⟨fun ⟨z, hz⟩ => hz ▸ z.property _ (𝟙 _) (hz.symm ▸ hy),
    fun hy' => ⟨⟨_, fun _ φ hc => hS φ hy hc hy'⟩, rfl⟩⟩

omit h in
/-- A crystal vanishes on a part of the points when it has zero values there. -/
theorem isZero_locus_iff (hS : ∀ {a b : X.obj}, (a ⟶ b) → IsReduced (X.p.obj a) →
      IsReduced (X.p.obj b) → a ∈ S → b ∈ S) {M : HoCrystals X} :
    IsZero ((hoPullback (restrictPointsι X (locusPoints S) locusPoints_of_hom)).obj M) ↔
      ZeroOver S M := by
  have h := zeroOver_locus_iff hS (Q := Set.univ) (M := M)
  rw [Set.univ_inter] at h
  exact isZero_iff_zeroOver_univ.trans h

/-- **Maps out of a crystal that vanishes off a cut-out locus** are seen on the locus. -/
theorem bijective_restrictClosed {M N : HoCrystals X} (hM : ZeroOver O M) : Function.Bijective
    ((hoPullback (restrictPointsι X (locusPoints S) locusPoints_of_hom)).map : (M ⟶ N) → _) :=
  (coversLocus_locusPoints h).bijective_hoPullback_map (fun _ _ _ =>
    ⟨fun _ _ e => ObjectProperty.hom_ext _ e, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩) h
      (OneLabel.mem_zeroCrystals_iff.2 hM)

/-- **A crystal that vanishes over a cut-out locus and over the complementary one** is zero. -/
theorem isZero_of_zeroOver {M : HoCrystals X} (hS : ZeroOver S M) (hO : ZeroOver O M) :
    IsZero M :=
  (IsZero.iff_id_eq_zero (C := StableHomotopy (isStableCategory_qcoh X.deRham)) M).2
    ((bijective_restrictClosed h hO).1 (((isZero_locus_iff h.mem_of_hom).2 hS).eq_of_src _ _))

omit [CharZero k] in
/-- The complement of a cut-out locus, with the points over algebras that are not reduced. -/
theorem cutOut_locusPoints : CutOut X S {a | locusPoints O a} := fun a ha =>
  (h a ha).imp fun _ ht b φ hb => ⟨(ht b φ hb).1, Iff.trans
    ⟨fun h' => h' b (𝟙 b) hb, fun h' _ ψ hc => h.mem_open_of_hom ψ hb hc h'⟩ (ht b φ hb).2⟩

/-- **Maps into a crystal that vanishes over a cut-out locus** are seen on the complement. -/
theorem bijective_restrictOpen {M N : HoCrystals X} (hN : ZeroOver S N) : Function.Bijective
    ((hoPullback (restrictPointsι X (locusPoints O) locusPoints_of_hom)).map : (M ⟶ N) → _) := by
  let ι := restrictPointsι X (locusPoints O) locusPoints_of_hom
  have := mono_dgPointsMap_restrictPointsι (X := X) (locusPoints O) locusPoints_of_hom
  obtain ⟨R, adj, _, _⟩ := exists_rightAdjoint_of_cutOut ι (cutOut_locusPoints h)
    (range_dgPointsMap_restrictPointsι (locusPoints O) locusPoints_of_hom)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh (restrictPoints X (locusPoints O) locusPoints_of_hom).deRham)
    (F := underlyingPullback (deRhamMap ι))
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  exact bijective_map_of_rightOrthogonal adj (fun K f hK =>
    (bijective_restrictClosed h ((isZero_locus_iff h.mem_open_of_hom).1 hK)).1
      (((isZero_locus_iff h.mem_of_hom).2 hN).eq_of_tgt _ _)) M

omit [CharZero k] in
/-- The cut-out loci of a part of the points. -/
theorem cutOut_restrictPoints (P : ObjectProperty X.obj)
    (hP : ∀ {a b : X.obj}, (a ⟶ b) → P a → P b) :
    CutOut (restrictPoints X P hP) ((restrictPointsι X P hP).obj ⁻¹' S)
      ((restrictPointsι X P hP).obj ⁻¹' O) :=
  fun a ha => (h a.obj ha).imp fun _ ht b φ hb => ht b.obj φ.hom hb

variable {S' O' : Set X.obj} (h' : CutOut X S' O') {E : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ X.toBasedCategory} (hΦ : CoversLocus Φ (S ∩ O'))
  (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) → Function.Bijective (Φ.map : (a ⟶ b) → _))

omit h [CharZero k] in
include h' hΦ in
/-- The points of a cover of a locally closed part lie in its open part. -/
theorem locusPoints_obj_of_inter (z : E.obj) : locusPoints O' (Φ.obj z) := fun c ψ hc => by
  obtain ⟨z', -, θ, hθ, -⟩ := Kashiwara.CutOut.exists_hom_map_lift Φ ψ
  have hb : X.p.obj (Φ.obj z') = X.p.obj c := IsHomLift.domain_eq X.p (𝟙 (X.p.obj c)) θ
  exact h'.mem_open_of_hom θ (hb.symm ▸ hc) hc
    (hΦ.mem z' ((Φ.w_obj z').symm.trans hb |>.symm ▸ hc)).2

include h' hΦ hff in
/-- **Maps between crystals that vanish off a locally closed part** are seen on a cover of it. -/
theorem bijective_hoPullback_map_inter {M N : HoCrystals X} (hM : ZeroOver O M)
    (hN : ZeroOver S' N) : Function.Bijective ((hoPullback Φ).map : (M ⟶ N) → _) := by
  let ι := restrictPointsι X (locusPoints O') locusPoints_of_hom
  have hO := locusPoints_obj_of_inter h' hΦ
  let Ψ : E.toBasedCategory ⥤ᵇ _ := restrictPointsLift (hP := locusPoints_of_hom) Φ hO
  have hcov : CoversLocus Ψ (ι.obj ⁻¹' S) :=
    { mem b hb := (hΦ.mem b hb).1
      exists_smooth a ha hred p :=
        (hΦ.exists_smooth a.obj ⟨ha, a.property _ (𝟙 _) hred⟩ hred p).imp
          fun _ ⟨m, hm⟩ => ⟨ObjectProperty.homMk m, hm⟩ }
  have h₂ := hcov.bijective_hoPullback_map
    (fun a b hb => bijective_map_restrictPointsLift hff hO a b hb)
    (cutOut_restrictPoints h _ locusPoints_of_hom) (M := (hoPullback ι).obj M)
    (N := (hoPullback ι).obj N) (OneLabel.mem_zeroCrystals_iff.2
      (zeroOver_pullback_iff.2 fun y hy => hM y hy.1))
  rw [show hoPullback Φ = hoPullback ι ⋙ hoPullback Ψ from (hoPullback_comp Ψ ι).symm]
  exact h₂.comp (bijective_restrictOpen h' hN)

/-- **Direct images from the complement** vanish over a cut-out locus. -/
theorem zeroOver_of_adjunction
    {R : StableHomotopy (isStableCategory_qcoh
        (restrictPoints X (locusPoints O) locusPoints_of_hom).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh X.deRham)}
    (adj : StableHomotopy.map _ _ (underlyingPullback (deRhamMap
      (restrictPointsι X (locusPoints O) locusPoints_of_hom))) ⊣ R) (K) : ZeroOver S (R.obj K) := by
  refine (isZero_locus_iff h.mem_of_hom).1 ?_
  obtain ⟨M, hM, ⟨i⟩⟩ := (coversLocus_locusPoints h).exists_hoPullback_iso (fun _ _ _ =>
    ⟨fun _ _ e => ObjectProperty.hom_ext _ e, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩) h
      ((hoPullback (restrictPointsι X (locusPoints S) locusPoints_of_hom)).obj (R.obj K))
  have hM' := OneLabel.mem_zeroCrystals_iff.1 hM
  have h₁ (f g : M ⟶ R.obj K) : f = g := (adj.homEquiv M K).symm.injective
    (((isZero_locus_iff h.mem_open_of_hom).2 hM').eq_of_src _ _)
  refine (IsZero.iff_id_eq_zero (C := StableHomotopy (isStableCategory_qcoh _)) _).2
    ((cancel_epi i.hom).1 ?_)
  obtain ⟨f, hf⟩ := (bijective_restrictClosed h hM' (N := R.obj K)).2 (i.hom ≫ 𝟙 _)
  exact hf.symm.trans ((congrArg _ (h₁ f _)).trans
    ((bijective_restrictClosed h hM' (N := R.obj K)).2 _).choose_spec)

/-- A crystal that vanishes over the complement of one closed part and over its intersection with a
second one vanishes over the second one. -/
theorem zeroOver_of_inter {S' O' : Set X.obj} (h' : CutOut X S' O') {M : HoCrystals X}
    (hO : ZeroOver O M) (hS : ZeroOver (S ∩ S') M) : ZeroOver S' M :=
  (isZero_locus_iff h'.mem_of_hom).1 (isZero_of_zeroOver
    (cutOut_restrictPoints h _ locusPoints_of_hom) ((zeroOver_locus_iff h'.mem_of_hom).2 hS)
    ((zeroOver_locus_iff h'.mem_of_hom).2 fun y hy => hO y hy.1))

include h' hΦ hff in
/-- **Crystals on a cover of a locally closed part** come from crystals that vanish off it. -/
theorem exists_hoPullback_iso_inter (K : HoCrystals E) :
    ∃ M : HoCrystals X, ZeroOver O M ∧ ZeroOver S' M ∧ Nonempty ((hoPullback Φ).obj M ≅ K) := by
  let κ := restrictPointsι X (locusPoints S) locusPoints_of_hom
  let V := locusPoints (κ.obj ⁻¹' O')
  let ι := restrictPointsι (restrictPoints X (locusPoints S) locusPoints_of_hom) V
    locusPoints_of_hom
  have hcut := cutOut_restrictPoints h' (locusPoints S) locusPoints_of_hom
  have hΘS := h.locusPoints_obj Φ fun b hb => (hΦ.mem b hb).1
  let Θ' : E.toBasedCategory ⥤ᵇ _ := restrictPointsLift (hP := locusPoints_of_hom) Φ hΘS
  have hΘV (z : E.obj) : V (Θ'.obj z) := fun c φ hc => locusPoints_obj_of_inter h' hΦ z _ φ.hom hc
  let Θ : E.toBasedCategory ⥤ᵇ _ := restrictPointsLift (hP := locusPoints_of_hom) Θ' hΘV
  have := Prestack.quasicategory_qcoh (deRham (restrictPoints _ V locusPoints_of_hom))
  have := Prestack.quasicategory_qcoh E.deRham
  have := InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_of_smooth (Φ := Θ)
    (fun a b hb => bijective_map_restrictPointsLift (bijective_map_restrictPointsLift hff hΘS) hΘV a
      b hb) fun a ha p => by
        obtain ⟨b, m, hm⟩ := hΦ.exists_smooth a.obj.obj ⟨a.obj.property _ (𝟙 _) ha,
          a.property _ (𝟙 _) ha⟩ ha p
        exact ⟨b, ObjectProperty.homMk (ObjectProperty.homMk m), hm⟩)
  have := mono_dgPointsMap_restrictPointsι V locusPoints_of_hom
  obtain ⟨R, adj, _, _⟩ := exists_rightAdjoint_of_cutOut ι (cutOut_locusPoints hcut)
    (range_dgPointsMap_restrictPointsι V locusPoints_of_hom)
  let K' := (hoPullback Θ).objPreimage K
  obtain ⟨M, hM, ⟨i⟩⟩ := (coversLocus_locusPoints h).exists_hoPullback_iso (fun _ _ _ =>
    ⟨fun _ _ e => ObjectProperty.hom_ext _ e, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩) h (R.obj K')
  have hM' := OneLabel.mem_zeroCrystals_iff.1 hM
  have hΦ' : hoPullback Φ = (hoPullback κ ⋙ hoPullback ι) ⋙ hoPullback Θ := by
    rw [hoPullback_comp, hoPullback_comp]
    rfl
  refine ⟨M, hM', zeroOver_of_inter h h' hM' ?_, ⟨?_⟩⟩
  · have : ZeroOver (κ.obj ⁻¹' S') ((hoPullback κ).obj M) := fun y hy n =>
      (forall_homologyVanishes_iff_of_hoObj_iso i y n).2 (zeroOver_of_adjunction hcut adj K' y hy n)
    exact Set.inter_comm S' S ▸ (zeroOver_locus_iff h.mem_of_hom).1 this
  · have c := @asIso _ _ _ _ _ (NatIso.isIso_app_of_isIso adj.counit K')
    rw [hΦ']
    exact (hoPullback Θ).mapIso ((hoPullback ι).mapIso i ≪≫ c) ≪≫
      (hoPullback Θ).objObjPreimageIso K

end SatakeTheory.MainEquivalence
