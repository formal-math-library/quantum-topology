import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Fibres
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.NaturalTransport

/-!
# Families of objects over a partition

Let `q : V ⟶ N(Fin_*)` be a symmetric monoidal infinity-category and `F` a functor to pointed finite
sets that natural inert maps divide into parts.  Then a family of objects of `V` over the values of
`F` is the same as a family over each part.

## Main definitions

* `InfinityCat.jointPullback`: points with an object over each of their images.
* `InfinityCat.IsPartition`: natural inert maps that divide finite sets into parts.

## Main results

* `InfinityCat.IsPartition.exists_transports`: families over the parts come from a family over the
  whole.
* `InfinityCat.IsPartition.equivalent_of_transports`: a family over the whole is determined by its
  parts.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {ι : Type} {V B S : SSet.{u}}

/-- The points of `S` with an object over each of their images under the maps `b i`. -/
abbrev jointPullback (q : V ⟶ B) (b : ι → (S ⟶ B)) : SSet.{u} :=
  Limits.pullback (Limits.Pi.map fun _ : ι => q) (Limits.Pi.lift b)

namespace jointPullback

variable (q : V ⟶ B) (b : ι → (S ⟶ B))

/-- The projection to `S`. -/
abbrev proj : jointPullback q b ⟶ S :=
  pullback.snd (Limits.Pi.map fun _ : ι => q) (Limits.Pi.lift b)

/-- The object over the image under `b i`. -/
abbrev member (i : ι) : jointPullback q b ⟶ V :=
  pullback.fst (Limits.Pi.map fun _ : ι => q) (Limits.Pi.lift b) ≫ Limits.Pi.π _ i

variable {q b}

theorem member_comp (i : ι) : member q b i ≫ q = proj q b ≫ b i := by
  have h := pullback.condition (f := Limits.Pi.map fun _ : ι => q) (g := Limits.Pi.lift b) =≫
    Limits.Pi.π _ i
  rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_π] at h
  exact (Category.assoc _ _ _).trans h

theorem hom_ext {K : SSet.{u}} {f g : K ⟶ jointPullback q b} (h : f ≫ proj q b = g ≫ proj q b)
    (h' : ∀ i, f ≫ member q b i = g ≫ member q b i) : f = g :=
  pullback.hom_ext (Limits.Pi.hom_ext _ _ fun i => by simpa only [Category.assoc] using h' i) h

/-- A point of `S` with objects over its images. -/
theorem exists_lift {K : SSet.{u}} (g : K ⟶ S) (a : ι → (K ⟶ V)) (h : ∀ i, a i ≫ q = g ≫ b i) :
    ∃ f : K ⟶ jointPullback q b, f ≫ proj q b = g ∧ ∀ i, f ≫ member q b i = a i :=
  ⟨pullback.lift (Limits.Pi.lift a) g (Limits.Pi.hom_ext _ _ fun i => by
    rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_π_assoc, h, Category.assoc,
      Limits.Pi.lift_π]), pullback.lift_snd _ _ _, fun i => by
    rw [pullback.lift_fst_assoc, Limits.Pi.lift_π]⟩

/-- The fibre over a vertex is the product of the fibres over its images. -/
theorem exists_fibre_iso (s : S _⦋0⦌) {v : ι → B _⦋0⦌} (hv : ∀ i, (b i).app _ s = v i) :
    ∃ M : (fibre (proj q b) s : SSet.{u}) ≅
        ∏ᶜ fun i : ULift.{u} ι => (fibre q (v i.down) : SSet.{u}),
      ∀ i, M.hom ≫ Limits.Pi.π _ i ≫ (fibre q (v i.down)).ι =
        (fibre (proj q b) s).ι ≫ member q b i.down := by
  let A (i : ι) : (fibre (proj q b) s : SSet.{u}) ⟶ (fibre q (v i) : SSet.{u}) :=
    Subcomplex.lift ((fibre (proj q b) s).ι ≫ member q b i)
      (range_le_fibre _ _ _ (by
        rw [Category.assoc, member_comp, ← Category.assoc, fibre_ι_comp, const_comp, hv]))
  have hA (i : ι) : A i ≫ (fibre q (v i)).ι = (fibre (proj q b) s).ι ≫ member q b i :=
    Subcomplex.lift_ι _ _
  let N (i : ULift.{u} ι) : SSet.{u} := fibre q (v i.down)
  obtain ⟨P, hPs, hP⟩ := exists_lift (q := q) (b := b) (SSet.const s : (∏ᶜ N) ⟶ S)
    (fun i => Limits.Pi.π N ⟨i⟩ ≫ (fibre q (v i)).ι) fun i => by
      rw [Category.assoc, fibre_ι_comp, comp_const, const_comp, hv]
  refine ⟨{ hom := Limits.Pi.lift fun i => A i.down
            inv := Subcomplex.lift P (range_le_fibre _ _ _ hPs)
            hom_inv_id := ?_
            inv_hom_id := Limits.Pi.hom_ext _ _ fun i => ?_ }, fun i => ?_⟩
  · rw [← cancel_mono (fibre (proj q b) s).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    refine hom_ext ?_ fun i => ?_
    · rw [Category.assoc, hPs, comp_const, fibre_ι_comp]
    · rw [Category.assoc, hP, Limits.Pi.lift_π_assoc, hA]
  · rw [Category.assoc, Limits.Pi.lift_π, Category.id_comp, ← cancel_mono (fibre q (v i.down)).ι,
      Category.assoc, hA, Subcomplex.lift_ι_assoc, hP]
  · rw [Limits.Pi.lift_π_assoc, hA]

/-- Joint families of objects of a coCartesian fibration form one. -/
theorem isCoCartesianFibration_proj (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration (proj q b) :=
  (IsCoCartesianFibration.piMap fun _ => hq).of_isPullback (IsPullback.of_hasPullback _ _)

/-- A joint family of coCartesian edges is coCartesian. -/
theorem isCoCartesianEdge {e : (jointPullback q b) _⦋1⦌}
    (he : ∀ i, IsCoCartesianEdge q ((member q b i).app _ e)) : IsCoCartesianEdge (proj q b) e :=
  IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) (IsCoCartesianEdge.piMap he)

/-- Joint families with equivalent members are equivalent. -/
theorem areNaturallyEquivalentOver {K : SSet.{u}} {f g : K ⟶ jointPullback q b}
    (hq : IsCoCartesianFibration q) (h : f ≫ proj q b = g ≫ proj q b)
    (h' : ∀ i, AreNaturallyEquivalentOver q (f ≫ member q b i) (g ≫ member q b i)) :
    AreNaturallyEquivalentOver (proj q b) f g := by
  choose v hv hv₀ hv₁ using fun i =>
    (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1 (h' i)
  obtain ⟨w, hw, hw'⟩ := exists_lift (q := q) (b := b) (fst K Δ[1] ≫ f ≫ proj q b) v fun i => by
    rw [(hv i).comp_eq, Category.assoc, member_comp]
    simp only [Category.assoc]
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy
    (isCoCartesianFibration_proj hq)).2 ⟨w, ⟨hw, fun k => isCoCartesianEdge fun i => ?_⟩,
      hom_ext ?_ fun i => ?_, hom_ext ?_ fun i => ?_⟩
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, hw']
    exact (hv i).component k
  · rw [Category.assoc, hw, ι₀_fst_assoc]
  · rw [Category.assoc, hw', hv₀]
  · rw [Category.assoc, hw, ι₁_fst_assoc, h]
  · rw [Category.assoc, hw', hv₁]

end jointPullback

variable {D : Type u} [Category.{0} D] {F : D ⥤ FinPtd.{u}} {G : ι → D ⥤ FinPtd.{u}}

/-- Natural maps *divide* pointed finite sets into parts if they are inert and every point survives
exactly one of them. -/
structure IsPartition (α : ∀ i, F ⟶ G i) : Prop where
  isInert : ∀ i d, FinPtd.IsInert ((α i).app d)
  existsUnique : ∀ d (j : Fin (F.obj d).card), ∃! i, (α i).app d j ≠ none

namespace IsPartition

variable {α : ∀ i, F ⟶ G i} (hα : IsPartition α) {K : SSet.{u}} {q : V ⟶ nerve FinPtd.{u}}

/-- The value of a functor at a vertex. -/
def value (F : D ⥤ FinPtd.{u}) (s : (nerve D) _⦋0⦌) : (nerve FinPtd.{u}) _⦋0⦌ :=
  NFin.pt (F.obj (nerveEquiv s)).card

theorem nerveMap_app_eq_value (F : D ⥤ FinPtd.{u}) (s : (nerve D) _⦋0⦌) :
    (nerveMap F).app _ s = value F s :=
  ComposableArrows.ext₀ rfl

/-- A transport along a natural transformation is on each fibre a functor associated to its
component. -/
theorem exists_isAssociatedFunctor {E : SSet.{u}} {p : E ⟶ nerve D} {t : E ⟶ V}
    {F G : D ⥤ FinPtd.{u}} {α : F ⟶ G} {R : E ⟶ V} (hR : IsNaturalTransport q p α t R)
    (s : (nerve D) _⦋0⦌) (e : (fibre p s : SSet.{u}) ≅ fibre q (value F s))
    (he : e.hom ≫ (fibre q (value F s)).ι = (fibre p s).ι ≫ t) :
    ∃ A : (fibre q (value F s) : SSet.{u}) ⟶ (fibre q (value G s) : SSet.{u}),
      IsAssociatedFunctor q (show (nerve FinPtd.{u}).Edge (value F s) (value G s) from
        nerve.edgeMk (α.app (nerveEquiv s))) A ∧
      e.hom ≫ A ≫ (fibre q (value G s)).ι = (fibre p s).ι ≫ R := by
  have hN : ((fibre p s).ι ≫ R) ≫ q = SSet.const (value G s) := by
    rw [Category.assoc, hR.finish_comp, ← Category.assoc, fibre_ι_comp, const_comp,
      nerveMap_app_eq_value]
  refine ⟨e.inv ≫ Subcomplex.lift ((fibre p s).ι ≫ R) (range_le_fibre _ _ _ hN),
    ?_, by rw [Category.assoc, e.hom_inv_id_assoc, Subcomplex.lift_ι]⟩
  obtain ⟨H, hH, h₀, h₁, hc⟩ := hR.precomp (e.inv ≫ (fibre p s).ι)
  refine ⟨H, ⟨?_, hc⟩, ?_, ?_⟩
  · rw [hH, Category.assoc, fibre_ι_comp, comp_const]
    refine Eq.trans ?_ (congrArg (snd _ _ ≫ ·) ((Equiv.eq_symm_apply _).2
      (FieldTheoryResults.DefectTriple.nerveHomotopy_component α s)))
    rw [← Category.assoc]
    refine congrArg (· ≫ nerveHomotopy α) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp
    · simp
  · rw [h₀, Category.assoc, ← he, e.inv_hom_id_assoc]
  · rw [h₁, Category.assoc, Category.assoc, Subcomplex.lift_ι]

include hα in
/-- The functors associated to the maps to the parts are jointly an equivalence. -/
theorem isEquivalence_pi_lift [hq : IsSymmetricMonoidal q] (s : (nerve D) _⦋0⦌)
    {A : ∀ i, (fibre q (value F s) : SSet.{u}) ⟶ (fibre q (value (G i) s) : SSet.{u})}
    (hA : ∀ i, IsAssociatedFunctor q (show (nerve FinPtd.{u}).Edge (value F s) (value (G i) s) from
      nerve.edgeMk ((α i).app (nerveEquiv s))) (A i)) :
    IsEquivalence (Limits.Pi.lift fun i : ULift.{u} ι => A i.down) :=
  isEquivalence_pi_lift_of_partition (p := q) (K := ULift.{u} ι)
    (k := fun i => ((G i.down).obj (nerveEquiv s)).card)
    (α := fun i => (α i.down).app (nerveEquiv s))
    (fun i => hα.isInert i.down _) (fun j => by
      obtain ⟨i, hi, h⟩ := hα.existsUnique _ j
      exact ⟨⟨i⟩, hi, fun i' h' => ULift.ext _ _ (h _ h')⟩) (fun i => hA i.down)

/-- Objects over the values of `F` with their parts. -/
theorem exists_toParts (hq : IsCoCartesianFibration q) (α : ∀ i, F ⟶ G i) :
    ∃ (R : ι → (Limits.pullback q (nerveMap F) ⟶ V))
      (T : Limits.pullback q (nerveMap F) ⟶ jointPullback q fun i => nerveMap (G i)),
      (∀ i, IsNaturalTransport q (pullback.snd q (nerveMap F)) (α i) (pullback.fst q (nerveMap F))
        (R i)) ∧ T ≫ jointPullback.proj _ _ = pullback.snd q (nerveMap F) ∧
      (∀ i, T ≫ jointPullback.member _ _ i = R i) ∧
      ∀ e, IsCoCartesianEdge (pullback.snd q (nerveMap F)) e →
        IsCoCartesianEdge (jointPullback.proj q fun i => nerveMap (G i)) (T.app _ e) := by
  choose R hR using fun i => exists_isNaturalTransport hq (α i)
    (pullback.condition :
      pullback.fst q (nerveMap F) ≫ q = pullback.snd q (nerveMap F) ≫ nerveMap F)
  obtain ⟨T, hT, hT'⟩ := jointPullback.exists_lift (pullback.snd q (nerveMap F)) R
    fun i => (hR i).finish_comp
  refine ⟨R, T, hR, hT, hT', fun e he => jointPullback.isCoCartesianEdge fun i => ?_⟩
  rw [← NatTrans.comp_app_apply, hT']
  exact (hR i).isCoCartesianEdge_app hq
    (hq.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback _ _) he)

variable {R : ι → (Limits.pullback q (nerveMap F) ⟶ V)}
  {T : Limits.pullback q (nerveMap F) ⟶ jointPullback q fun i => nerveMap (G i)}
  (hR : ∀ i, IsNaturalTransport q (pullback.snd q (nerveMap F)) (α i) (pullback.fst q (nerveMap F))
    (R i))
  (hT : T ≫ jointPullback.proj _ _ = pullback.snd q (nerveMap F))
  (hT' : ∀ i, T ≫ jointPullback.member _ _ i = R i)
  (hTe : ∀ e, IsCoCartesianEdge (pullback.snd q (nerveMap F)) e →
    IsCoCartesianEdge (jointPullback.proj q fun i => nerveMap (G i)) (T.app _ e))
  [hq : IsSymmetricMonoidal q]

include hα hR hT hT' hTe in
/-- **Objects over the values of `F` are families of objects over the parts.** -/
theorem isEquivalence_toParts : IsEquivalence T := by
  have hq' : IsCoCartesianFibration q := hq.isCoCartesianFibration
  have sq := IsPullback.of_hasPullback q (nerveMap F)
  suffices h : ∀ (p : Limits.pullback q (nerveMap F) ⟶ nerve D)
      (hp : T ≫ jointPullback.proj _ _ = p), IsCoCartesianFibration p →
      (∀ e, IsCoCartesianEdge p e →
        IsCoCartesianEdge (jointPullback.proj q fun i => nerveMap (G i)) (T.app _ e)) →
      (∀ b, IsEquivalence (fibreMap T hp b)) → IsEquivalence T from
    h _ hT (hq'.of_isPullback sq) hTe fun s => by
      obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq (nerveMap_app_eq_value F s)
      obtain ⟨M, hM⟩ := jointPullback.exists_fibre_iso (q := q) (b := fun i => nerveMap (G i)) s
        fun i => nerveMap_app_eq_value (G i) s
      choose A hA hAe using fun i => exists_isAssociatedFunctor (hR i) s e he
      have key : fibreMap T hT s =
          e.hom ≫ Limits.Pi.lift (fun i : ULift.{u} ι => A i.down) ≫ M.inv := by
        rw [← cancel_mono M.hom, Category.assoc, Category.assoc, M.inv_hom_id, Category.comp_id]
        refine Limits.Pi.hom_ext _ _ fun i => ?_
        rw [← cancel_mono (fibre q (value (G i.down) s)).ι, Category.assoc, Category.assoc,
          Category.assoc, Category.assoc, hM, Limits.Pi.lift_π_assoc, hAe, fibreMap,
          Subcomplex.lift_ι_assoc, Category.assoc, hT']
      rw [key]
      exact (hα.isEquivalence_pi_lift s hA).iso_comp_iso e M.symm
  rintro p rfl hp hc hfib
  exact isEquivalence_of_fibrewise (jointPullback.isCoCartesianFibration_proj hq') hp hc hfib

include hα hR hT hT' hTe in
/-- Families of objects over the parts give objects over the values of `F`. -/
theorem exists_ofParts :
    ∃ J : (jointPullback q fun i => nerveMap (G i)) ⟶ Limits.pullback q (nerveMap F),
    J ≫ pullback.snd q (nerveMap F) = jointPullback.proj _ _ ∧
      AreNaturallyEquivalentOver (pullback.snd q (nerveMap F)) (T ≫ J) (𝟙 _) ∧
      AreNaturallyEquivalentOver (jointPullback.proj q fun i => nerveMap (G i)) (J ≫ T) (𝟙 _) := by
  have hq' : IsCoCartesianFibration q := hq.isCoCartesianFibration
  have hE := hq'.of_isPullback (IsPullback.of_hasPullback q (nerveMap F))
  have := (jointPullback.isCoCartesianFibration_proj (b := fun i => nerveMap (G i)) hq').1
  have := hE.1
  obtain ⟨J, N, N', hJ, ⟨h₀, h₁, h, hi⟩, h₀', h₁', h', hi'⟩ :=
    (hα.isEquivalence_toParts hR hT hT' hTe).exists_inverse_over_isofibration
      (isIsofibration_of_isCoCartesianFibration hE) hT
  exact ⟨J, hJ, areNaturallyEquivalentOver_of_transformation N h₀ h₁
    (by rw [h, Category.assoc, hJ, hT]) hi, areNaturallyEquivalentOver_of_transformation N' h₀' h₁'
      (by rw [h', Category.assoc, hT, hJ]) hi'⟩

omit hq in
include hR in
/-- Objects over the values of `F` with given parts. -/
theorem exists_toTotal (hq : IsCoCartesianFibration q) {g : K ⟶ nerve D} {a : K ⟶ V}
    {b : ι → (K ⟶ V)} (h : ∀ i, IsNaturalTransport q g (α i) a (b i))
    (ha : a ≫ q = g ≫ nerveMap F) : ∃ f : K ⟶ Limits.pullback q (nerveMap F),
      f ≫ pullback.fst q (nerveMap F) = a ∧ f ≫ pullback.snd q (nerveMap F) = g ∧
        ∀ i, AreNaturallyEquivalentOver q (f ≫ R i) (b i) := by
  have := hq.1
  refine ⟨pullback.lift a g ha, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, fun i => ?_⟩
  have hRi := (hR i).precomp (pullback.lift a g ha)
  rw [pullback.lift_fst, pullback.lift_snd] at hRi
  exact hRi.equivalent hq (h i) (CatTransfer.areNaturallyEquivalentOver_rfl a)

section Transports

variable {g : K ⟶ nerve D} {a a' : K ⟶ V} {b b' : ι → (K ⟶ V)}

include hα in
/-- **Objects over the parts come from objects over the values of `F`.** -/
theorem exists_transports (hb : ∀ i, b i ≫ q = g ≫ nerveMap (G i)) :
    ∃ a, a ≫ q = g ≫ nerveMap F ∧ ∀ i, IsNaturalTransport q g (α i) a (b i) := by
  have hq' : IsCoCartesianFibration q := hq.isCoCartesianFibration
  have := hq'.1
  obtain ⟨R, T, hR, hT, hT', hTe⟩ := exists_toParts hq' α
  obtain ⟨J, hJ, -, hJT⟩ := hα.exists_ofParts hR hT hT' hTe
  obtain ⟨f, hf, hf'⟩ := jointPullback.exists_lift g b hb
  refine ⟨(f ≫ J) ≫ pullback.fst _ _, ?_, fun i => ?_⟩
  · rw [Category.assoc, pullback.condition, Category.assoc, reassoc_of% hJ, reassoc_of% hf]
  have h := (hR i).precomp (f ≫ J)
  rw [Category.assoc, hJ, hf] at h
  refine h.trans_equivalent hq' ?_
  have h' := (CatTransfer.areNaturallyEquivalentOver_comp_left f hJT).comp_of_comm _ _
    (jointPullback.member_comp i)
  rwa [Category.comp_id, hf', Category.assoc, Category.assoc, hT', ← Category.assoc] at h'

variable (h : ∀ i, IsNaturalTransport q g (α i) a (b i)) (ha : a ≫ q = g ≫ nerveMap F)

include hα h ha in
/-- **Objects over the values of `F` are determined by their parts.** -/
theorem equivalent_of_transports (h' : ∀ i, IsNaturalTransport q g (α i) a' (b' i))
    (ha' : a' ≫ q = g ≫ nerveMap F) (hb : ∀ i, AreNaturallyEquivalentOver q (b i) (b' i)) :
    AreNaturallyEquivalentOver q a a' := by
  have hq' : IsCoCartesianFibration q := hq.isCoCartesianFibration
  have hE := hq'.of_isPullback (IsPullback.of_hasPullback q (nerveMap F))
  have := hE.1
  have := hq'.1
  obtain ⟨R, T, hR, hT, hT', hTe⟩ := exists_toParts hq' α
  obtain ⟨J, hJ, hTJ, -⟩ := hα.exists_ofParts hR hT hT' hTe
  obtain ⟨f, rfl, hf, hfR⟩ := exists_toTotal hR hq' h ha
  obtain ⟨f', rfl, hf', hfR'⟩ := exists_toTotal hR hq' h' ha'
  have hfT : AreNaturallyEquivalentOver (jointPullback.proj q fun i => nerveMap (G i))
      (f ≫ T) (f' ≫ T) := by
    refine jointPullback.areNaturallyEquivalentOver hq' (by simp only [Category.assoc, hT, hf, hf'])
      fun i => ?_
    simp only [Category.assoc, hT']
    exact CatTransfer.areNaturallyEquivalentOver_trans hq' (hfR i)
      (CatTransfer.areNaturallyEquivalentOver_trans hq' (hb i)
        (CatTransfer.areNaturallyEquivalentOver_symm hq' (hfR' i)))
  have key (f : K ⟶ Limits.pullback q (nerveMap F)) :
      AreNaturallyEquivalentOver (pullback.snd q (nerveMap F)) ((f ≫ T) ≫ J) f := by
    simpa only [Category.comp_id, Category.assoc] using
      CatTransfer.areNaturallyEquivalentOver_comp_left f hTJ
  have := CatTransfer.areNaturallyEquivalentOver_trans hE
    (CatTransfer.areNaturallyEquivalentOver_symm hE (key f))
    (CatTransfer.areNaturallyEquivalentOver_trans hE
      (CatTransfer.areNaturallyEquivalentOver_comp_right J hJ hfT) (key f'))
  exact this.comp_of_comm _ _ pullback.condition

include hα h ha in
/-- Objects over the values of `F` carry an edge to a coCartesian edge if their parts do. -/
theorem isCoCartesianEdge_app {e : K _⦋1⦌} (he : ∀ i, IsCoCartesianEdge q ((b i).app _ e)) :
    IsCoCartesianEdge q (a.app _ e) := by
  have hq' : IsCoCartesianFibration q := hq.isCoCartesianFibration
  have sq := IsPullback.of_hasPullback q (nerveMap F)
  obtain ⟨R, T, hR, hT, hT', hTe⟩ := exists_toParts hq' α
  obtain ⟨f, rfl, -, hfR⟩ := exists_toTotal hR hq' h ha
  refine hq'.isCoCartesianEdge_app_of_isPullback sq
    ((hα.isEquivalence_toParts hR hT hT' hTe).isCoCartesianEdge_of_map hT (hq'.of_isPullback sq)
      (jointPullback.isCoCartesianFibration_proj hq') hTe _
        (jointPullback.isCoCartesianEdge fun i => ?_))
  have h' := (CatTransfer.isCoCartesianEdge_app_iff hq' (hfR i) e).2 (he i)
  rwa [← hT', NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h'

end Transports

omit hq in
/-- A partition restricts along functors. -/
theorem whiskerLeft {D' : Type u} [Category.{0} D'] {α : ∀ i, F ⟶ G i} (hα : IsPartition α)
    (E : D' ⥤ D) : IsPartition fun i => E.whiskerLeft (α i) :=
  ⟨fun i d => hα.isInert i (E.obj d), fun d => hα.existsUnique (E.obj d)⟩

end IsPartition

/-- Families of objects over the empty set are all equivalent. -/
theorem areNaturallyEquivalentOver_of_card_eq_zero {q : V ⟶ nerve FinPtd.{u}}
    [IsSymmetricMonoidal q] (hF : ∀ d, (F.obj d).card = 0) {K : SSet.{u}} {g : K ⟶ nerve D}
    {a a' : K ⟶ V} (ha : a ≫ q = g ≫ nerveMap F) (ha' : a' ≫ q = g ≫ nerveMap F) :
    AreNaturallyEquivalentOver q a a' := by
  have : IsPartition (ι := Empty) (F := F) (G := fun i => i.elim) fun i => i.elim :=
    ⟨fun i => i.elim, fun d j => ((hF d ▸ j : Fin 0)).elim0⟩
  exact this.equivalent_of_transports (b := fun i => i.elim) (b' := fun i => i.elim)
    (fun i => i.elim) ha (fun i => i.elim) ha' fun i => i.elim

end InfinityCat
