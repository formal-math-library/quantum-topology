import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Devissage
import Canon.Lemmas.SatakeTheory.Tori.Characters.Extensions

/-!
# Morphisms of crystals tested on finitely many loci

Let `S i`, `O i` be cut out in `W` for `i < n`, and let `M` be a sheaf on a prestack over `W_dR`
without homology over the intersection of the `O i`.  Morphisms out of `M` vanish as soon as they
do on the `S i`, when on the intersections of these there are no morphisms of negative degree.

## Main definitions

* `SatakeTheory.Tori.restrictTo`: restriction to a cut-out locus;
* `SatakeTheory.Tori.AcyclicOver`: no homology over a locus.

## Main results

* `SatakeTheory.Tori.AcyclicOver.subsingleton_restrictTo`: morphisms on a locus out of a sheaf
  supported on a second one;
* `SatakeTheory.Tori.exists_locusTriangle`: the triangle of a locus;
* `SatakeTheory.Tori.AcyclicOver.subsingleton_hom`: morphisms tested on finitely many loci.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite
  MonoidalCategory CartesianMonoidalCategory SSet DerivedGeometry InfinityCat InfinityFoundations

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

section

variable {k : Type u} [CommRing k] {W : ClassicalPrestack k} {S O S' O' O'' : Set W.obj}

/-- A point of the first of two cut-out loci that avoids their intersection avoids the second. -/
theorem mem_open_of_mem_inter (h : CutOut W S O) (h' : CutOut W S' O')
    (h'' : CutOut W (S ∩ S') O'') {a : W.obj} (ha : IsReduced (W.p.obj a)) (haS : a ∈ S)
    (haO : a ∈ O'') : a ∈ O' := by
  obtain ⟨t, ht⟩ := h' a ha
  obtain ⟨t'', ht''⟩ := h'' a ha
  refine (ht a (𝟙 a) ha).2.2 ?_
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let π : W.p.obj a ⟶ CommAlgCat.of k ((W.p.obj a : Type u) ⧸ m) :=
    CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m)
  obtain ⟨d, χ, hχ⟩ := W.exists_lift a π
  have hd : W.p.obj d = _ := IsHomLift.codomain_eq W.p π χ
  have : Nontrivial ((W.p.obj a : Type u) ⧸ m) := Ideal.Quotient.nontrivial_iff.2 hm.ne_top
  have hnt : Nontrivial (W.p.obj d) := by rw [hd]; infer_instance
  have hred : IsReduced (W.p.obj d) := by rw [hd]; infer_instance
  have hS' : d ∈ S' := (ht d χ hred).1.2 fun x hx => by
    rw [IsHomLift.fac' W.p π χ]
    simp only [eqToHom_refl, Category.id_comp]
    show (eqToHom hd.symm).hom (π.hom x) = 0
    rw [show π.hom x = 0 from Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span
      ⟨x, hx, by simp⟩)), map_zero]
  have h₁ := (ht'' d χ hred).1.1 ⟨h.mem_of_hom χ ha hred haS, hS'⟩
  have h₂ := (ht'' a (𝟙 a) ha).2.1 haO
  have h₃ := congrArg (Ideal.map (W.p.map χ).hom) h₂
  rw [W.p.map_id, Ideal.map_top, Ideal.map_span, Set.image_image] at h₃
  have h₄ : Ideal.span ((fun x => (W.p.map χ).hom ((𝟙 (W.p.obj a) : _ ⟶ _).hom x)) ''
      (t'' : Set (W.p.obj a))) ≤ ⊥ := Ideal.span_le.2 fun y ⟨x, hx, e⟩ => e ▸ h₁ x hx
  rw [h₃, top_le_iff] at h₄
  exact bot_ne_top h₄

end

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k}
  {S O S' O' S'' O'' : Set W.obj}
  {U : Prestack k} (t : U ⟶ deRham W)

/-- Restriction to the part over a cut-out locus. -/
abbrev restrictTo (h : CutOut W S O) : qcohHo.obj (op U) ⥤
    qcohHo.obj (op (subprestack _ (subprestack.preimage_closed h.deRhamSet_closed t))) :=
  sheafPullback (subprestackMap _ (subprestack.preimage_closed h.deRhamSet_closed t))

/-- A sheaf has no homology at the dg points over a set of points. -/
def AcyclicOver (O : Set W.obj) (N : qcohHo.obj (op U)) : Prop :=
  ∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W O), ∀ n a,
    ((valueTuple U N.as.as y).obj a).toDGModule.HomologyVanishes n

variable {t}

/-- Sheaves without homology over a set of points have zero values over it. -/
theorem AcyclicOver.zeroValuesOn {N : qcohHo.obj (op U)} (hN : AcyclicOver t O N) :
    ZeroValuesOn (isCoCartesianFibration_moduleFamilyProj k) (deRhamSet W O) t N := fun b hb =>
  ⟨(dgPoints.algebra U).app _ b, _,
    isZeroVertex_app_iso (moduleFibreIso _).symm
      (isZeroVertex_of_forall_homologyVanishes
        (x := (underlyingEvaluation U b).app _ N.as.as)
        fun a n => hN b hb n a),
    moduleFibreIso_inv_underlyingEvaluation N.as.as b⟩

/-- Morphisms out of a sheaf without homology over the complementary locus are determined on the
locus. -/
theorem AcyclicOver.bijective_map (h : CutOut W S O) {N : qcohHo.obj (op U)}
    (hN : AcyclicOver t O N) (G : qcohHo.obj (op U)) :
    Function.Bijective fun f : N ⟶ G => (restrictTo t h).map f := by
  obtain ⟨L, hL, hff, himg⟩ := h.exists_isLeftAdjoint_restriction t
  exact bijective_map_of_zeroValuesOn h.deRhamSet_closed
    (isCoCartesianFibration_moduleFamilyProj k) _ t hL hff himg N hN.zeroValuesOn G

variable (t) in
/-- Restriction to a smaller locus factors through the larger one. -/
theorem exists_restrictTo_comp (h : CutOut W S O) (h'' : CutOut W S'' O'') (hS : S'' ⊆ S) :
    ∃ F, restrictTo t h'' = restrictTo t h ⋙ F :=
  ⟨sheafPullback (subprestack.map (subprestack.preimage_closed h.deRhamSet_closed t) (𝟙 U)
    (subprestack.preimage_closed h''.deRhamSet_closed t) fun _ hx => hS hx),
    (congrArg sheafPullback ((subprestack.map_ι _ _ _ _).trans (Category.comp_id _)).symm).trans
      (sheafPullback_comp _ _)⟩

variable (t) in
/-- The part of a sheaf supported on a cut-out locus. -/
theorem exists_part (h : CutOut W S O) (M : qcohHo.obj (op U)) :
    ∃ (N : qcohHo.obj (op U)) (f : N ⟶ M), AcyclicOver t O N ∧ IsIso ((restrictTo t h).map f) ∧
      ∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W S), ∀ n,
        (∀ a, ((valueTuple U N.as.as y).obj a).toDGModule.HomologyVanishes n) ↔
          ∀ a, ((valueTuple U M.as.as y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨N, f, hN, hf, hpt⟩ := h.exists_supportedPart t M
  refine ⟨N, f, fun y hy n => homologyVanishes_of_mem_zeroSections hN hy n, hf, fun y hy n => ?_⟩
  have hR := CoherentNerve.eq_vertexOf_obj ((dgPoints.algebra U).app _ y)
  exact forall_homologyVanishes_iff_of_iso hR (@asIso _ _ _ _ _ (hpt _ y hR hy)) n

/-- A sheaf supported on a second locus has a part on the first one, supported on both. -/
theorem AcyclicOver.exists_part (h : CutOut W S O) (h' : CutOut W S' O') (h'' : CutOut W S'' O'')
    (hS : S'' = S ∩ S') {N : qcohHo.obj (op U)} (hN : AcyclicOver t O' N) :
    ∃ (N₁ : qcohHo.obj (op U)) (f : N₁ ⟶ N), AcyclicOver t O N₁ ∧ AcyclicOver t O'' N₁ ∧
      IsIso ((restrictTo t h).map f) ∧ IsIso ((restrictTo t h'').map f) := by
  subst hS
  obtain ⟨N₁, f, hO₁, hf, hpt⟩ := Tori.exists_part t h N
  obtain ⟨F, hF⟩ := exists_restrictTo_comp t h h'' Set.inter_subset_left
  refine ⟨N₁, f, hO₁, fun y hy n => ?_, hf, ?_⟩
  · exact h.homologyVanishes_of_subset t N₁.as.as
      (fun a b g => h''.deRhamSet_open_closed _ _ (g.map (Hom.points t))) (fun z hz hzS m =>
        (hpt z hzS m).2 (hN z
          (mem_open_of_mem_inter h h' h'' (isReduced_obj_deRhamPoints _) hzS hz) m))
      (fun z _ hzO => hO₁ z hzO) hy n
  · rw [hF]
    exact @Functor.map_isIso _ _ _ _ _ _ F _ hf

/-- **Morphisms on a locus out of a sheaf supported on a second locus** are equal once they are
on the intersection. -/
theorem AcyclicOver.restrictTo_map_injective (h : CutOut W S O) (h' : CutOut W S' O')
    (h'' : CutOut W S'' O'') (hS : S'' = S ∩ S') {N G : qcohHo.obj (op U)}
    (hN : AcyclicOver t O' N) {f g : N ⟶ G}
    (H : (restrictTo t h'').map f = (restrictTo t h'').map g) :
    (restrictTo t h).map f = (restrictTo t h).map g := by
  obtain ⟨N₁, e, -, hO'', he, -⟩ := hN.exists_part h h' h'' hS
  rw [← cancel_epi ((restrictTo t h).map e), ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ ((hO''.bijective_map h'' G).1 (by simp only [Functor.map_comp, H]))

/-- Morphisms on a locus out of a sheaf supported on a second locus vanish once they do on the
intersection. -/
theorem AcyclicOver.subsingleton_restrictTo (h : CutOut W S O) (h' : CutOut W S' O')
    (h'' : CutOut W S'' O'') (hS : S'' = S ∩ S') {N G : qcohHo.obj (op U)}
    (hN : AcyclicOver t O' N)
    (H : Subsingleton ((restrictTo t h'').obj N ⟶ (restrictTo t h'').obj G)) :
    Subsingleton ((restrictTo t h).obj N ⟶ (restrictTo t h).obj G) := by
  obtain ⟨N₁, f, hO, hO'', hf, hf''⟩ := hN.exists_part h h' h'' hS
  have hsub : Subsingleton (N₁ ⟶ G) := ⟨fun a b => (hO''.bijective_map h'' G).1
    ((subsingleton_hom_of_isIso _ hf'' H).allEq _ _)⟩
  refine ⟨fun a b => ?_⟩
  rw [← cancel_epi ((restrictTo t h).map f)]
  obtain ⟨a', ha'⟩ := (hO.bijective_map h G).2 ((restrictTo t h).map f ≫ a)
  obtain ⟨b', hb'⟩ := (hO.bijective_map h G).2 ((restrictTo t h).map f ≫ b)
  exact ha'.symm.trans ((congrArg _ (hsub.allEq a' b')).trans hb')

/-- A sheaf is zero exactly when it has no homology at any dg point. -/
theorem isZero_iff_forall_homologyVanishes {Y : Prestack k} (M : qcohHo.obj (op Y)) :
    IsZero M ↔ ∀ y n a, ((valueTuple Y M.as.as y).obj a).toDGModule.HomologyVanishes n := by
  have := quasicategory_dgAlgebra k
  exact isZero_hoObj_iff_forall_homologyVanishes (isStableCategory_qcoh Y)
    (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange Y).2.2 M.as.as

/-- A sheaf without homology over a locus restricts to zero. -/
theorem AcyclicOver.isZero_restrictTo (h : CutOut W S O) {N : qcohHo.obj (op U)}
    (hN : AcyclicOver t S N) : IsZero ((restrictTo t h).obj N) := by
  refine (isZero_iff_forall_homologyVanishes _).2 fun y n => ?_
  have hval := valueTuple_pullback
    (subprestackMap _ (subprestack.preimage_closed h.deRhamSet_closed t)) N.as.as y
  refine hval.symm ▸ hN _ ?_ n
  rw [← subprestack.dgPointsIso_hom_ι]
  exact (vertex_mem_fullSubcomplex_iff _).1 (((subprestack.dgPointsIso _).hom.app _ y).2)

variable [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
    ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Triangle (qcohHo.obj (op T)),
        K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)

include hψ in
variable (t) in
/-- The triangle of a cut-out locus. -/
theorem exists_locusTriangle (h : CutOut W S O) (M : qcohHo.obj (op U)) :
    ∃ (N C : qcohHo.obj (op U)) (f : N ⟶ M) (g : M ⟶ C) (d : C ⟶ N⟦(1 : ℤ)⟧),
      Triangle.mk f g d ∈ distTriang (qcohHo.obj (op U)) ∧ AcyclicOver t O N ∧
      AcyclicOver t S C ∧ ∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W O), ∀ n,
        (∀ a, ((valueTuple U C.as.as y).obj a).toDGModule.HomologyVanishes n) ↔
          ∀ a, ((valueTuple U M.as.as y).obj a).toDGModule.HomologyVanishes n := by
  let _ : HasShift (hoFunctor.obj (QCoh U : SSet.{u + 1})) ℤ := iH U
  let _ : Preadditive (hoFunctor.obj (QCoh U : SSet.{u + 1})) := iP U
  have : HasZeroObject (hoFunctor.obj (QCoh U : SSet.{u + 1})) := iZ U
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh U : SSet.{u + 1})) n).Additive := iA U
  let _ : Pretriangulated (hoFunctor.obj (QCoh U : SSet.{u + 1})) := iT U
  obtain ⟨ψ, hdist⟩ := hψ U
  obtain ⟨T, hT, rfl, hN, hC, -, hC'⟩ := h.exists_triangle t ψ hdist M
  exact ⟨T.obj₁, T.obj₃, T.mor₁, T.mor₂, T.mor₃, hT, hN, hC, hC'⟩

/-- The intersection of the first complementary loci. -/
def openPart (O : ℕ → Set W.obj) (n : ℕ) : Set W.obj := ⋂ i < n, O i

variable [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]

include hψ in
/-- **Morphisms tested on finitely many loci**: let `M` have no homology over the intersection of
the complementary loci.  If there are no morphisms of degree at most zero from `M` to `G` on the
intersections of the loci, there are none at all, and a morphism of degree one vanishes as soon as
it does on each locus. -/
theorem AcyclicOver.subsingleton_hom (n : ℕ) (S O : ℕ → Set W.obj)
    (h : ∀ i < n, CutOut W (S i) (O i)) (𝒮 : Set (Set W.obj)) (h𝒮 : ∀ T ∈ 𝒮, ∃ O', CutOut W T O')
    (hmem : ∀ i < n, S i ∈ 𝒮) (hinter : ∀ T ∈ 𝒮, ∀ i < n, T ∩ S i ∈ 𝒮)
    {M G : qcohHo.obj (op U)} (hM : AcyclicOver t (openPart O n) M)
    (hG : ∀ T ∈ 𝒮, ∀ (O' : Set W.obj) (hT : CutOut W T O') (m : ℤ), m ≤ 0 →
      Subsingleton ((restrictTo t hT).obj M ⟶ (restrictTo t hT).obj (G⟦m⟧))) :
    (∀ m : ℤ, m ≤ 0 → Subsingleton (M ⟶ G⟦m⟧)) ∧
      ∀ f : M ⟶ G⟦(1 : ℤ)⟧, (∀ i (hi : i < n), (restrictTo t (h i hi)).map f = 0) → f = 0 := by
  induction n generalizing M with
  | zero =>
    have h0 : IsZero M := (isZero_iff_forall_homologyVanishes M).2 fun y n => hM y (by
      show _ ∈ openPart O 0
      simp [openPart]) n
    exact ⟨fun m _ => ⟨fun a b => h0.eq_of_src a b⟩, fun f _ => h0.eq_of_src f 0⟩
  | succ n ih =>
    have hn := h n n.lt_succ_self
    obtain ⟨N, C, f, g, d, hT, hN, hC, hCO⟩ := exists_locusTriangle t hψ hn M
    have hfS : IsIso ((restrictTo t hn).map f) := by
      refine (Triangle.isZero₃_iff_isIso₁ _ ((restrictTo t hn).map_distinguished _ hT)).1 ?_
      exact hC.isZero_restrictTo hn
    -- morphisms out of the part on the last locus
    have hNT : ∀ T ∈ 𝒮, ∀ (O' : Set W.obj) (hT : CutOut W T O') (m : ℤ), m ≤ 0 →
        Subsingleton ((restrictTo t hT).obj N ⟶ (restrictTo t hT).obj (G⟦m⟧)) := by
      intro T hTS O' hT' m hm
      obtain ⟨O'', h''⟩ := h𝒮 _ (hinter T hTS n n.lt_succ_self)
      obtain ⟨F, hF⟩ := exists_restrictTo_comp t hn h'' Set.inter_subset_right
      refine hN.subsingleton_restrictTo hT' hn h'' rfl (subsingleton_hom_of_isIso
        ((restrictTo t h'').map f) ?_
        (hG _ (hinter T hTS n n.lt_succ_self) O'' h'' m hm))
      rw [hF]
      exact @Functor.map_isIso _ _ _ _ _ _ F _ hfS
    -- the part off the last locus
    have hCopen : AcyclicOver t (openPart O n) C := fun y hy m => by
      refine hn.homologyVanishes_of_subset t C.as.as (fun a b e ha => ?_)
        (fun z _ hz => hC z hz) (fun z hz hzO m => (hCO z hzO m).2 (hM z ?_ m)) hy m
      · exact Set.mem_iInter₂.2 fun i hi => (h i (hi.trans n.lt_succ_self)).deRhamSet_open_closed
          _ _ (e.map (Hom.points t)) (Set.mem_iInter₂.1 ha i hi)
      · refine Set.mem_iInter₂.2 fun i hi => ?_
        rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
        · exact Set.mem_iInter₂.1 hz i hi
        · exact hzO
    obtain ⟨h₁, h₂⟩ := ih (fun i hi => h i (hi.trans n.lt_succ_self))
      (fun i hi => hmem i (hi.trans n.lt_succ_self))
      (fun T hT i hi => hinter T hT i (hi.trans n.lt_succ_self)) hCopen
      (fun T hTS O' hT' m hm => ⟨fun a b => sub_eq_zero.1 (eq_zero_of_map_comp_eq_zero
        (restrictTo t hT') hT (sub_add_cancel m 1) (hNT T hTS O' hT' (m - 1) (by omega)) (a - b)
        ((hG T hTS O' hT' m hm).allEq _ _))⟩)
    refine ⟨fun m hm => ⟨fun a b => sub_eq_zero.1 ?_⟩, fun u hu => ?_⟩
    · have hNG : f ≫ (a - b) = 0 := (hN.bijective_map hn _).1
        ((subsingleton_hom_of_isIso _ hfS (hG _ (hmem n n.lt_succ_self) _ hn m hm)).allEq _ _)
      obtain ⟨c, hc⟩ := Triangle.yoneda_exact₂ _ hT _ hNG
      exact hc.trans ((congrArg _ ((h₁ m hm).allEq c 0)).trans comp_zero)
    · have hNG : f ≫ u = 0 := (hN.bijective_map hn _).1 (by
        simp only [Functor.map_comp, hu n n.lt_succ_self, comp_zero, Functor.map_zero])
      obtain ⟨c, hc⟩ := Triangle.yoneda_exact₂ _ hT _ hNG
      have hc0 : c = 0 := h₂ c fun i hi => by
        refine eq_zero_of_map_comp_eq_zero (restrictTo t (h i (hi.trans n.lt_succ_self))) hT
          (zero_add 1) (hNT _ (hmem i (hi.trans n.lt_succ_self)) _ _ 0 le_rfl) _ ?_
        refine ((restrictTo t (h i (hi.trans n.lt_succ_self))).map_comp g c).symm.trans ?_
        exact (congrArg _ hc.symm).trans (hu i (hi.trans n.lt_succ_self))
      exact hc.trans ((congrArg _ hc0).trans comp_zero)

end SatakeTheory.Tori

end
