import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PureCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.NegatedShifts
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.InvariantPoints

/-!
# Pure crystals seen along a section

Let a crystal on a prestack be negated by an involution and vanish over an open part, and let
pullback to a second prestack be bijective on the maps from such crystals to negated ones.  The
crystal is pure along a cut-out locus when all maps from its pullback to crystals supported in the
preimage of the locus factor through one map, to a crystal that is a shift of it on the preimage.

## Main results

* `SatakeTheory.mem_zeroCrystals_of_bijective`: supported parts vanish where the crystal does.
* `SatakeTheory.isPure_of_hoPullback`: pure crystals and pullback.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsTheory
open DerivedGeometry.ClassicalPrestack (dmodPullback restrictPointsι)
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)

noncomputable section

namespace SatakeTheory

/-- **Pure objects are seen by a functor** that is bijective on the maps from them to the class. -/
theorem isPure_of_functor {A B : Type*} [Category* A] [Category* B] (Φ : A ⥤ B)
    {𝒵 : ObjectProperty A} {R : A → A → Prop} {J G G' : A} (hG : 𝒵 G) (hG' : 𝒵 G') (hR : R G G')
    {γ : G ⟶ J} (hγ : ∀ M, 𝒵 M → Function.Bijective fun g : M ⟶ G => g ≫ γ) {T : B}
    (i : Φ.obj G' ≅ T) (τ : Φ.obj J ⟶ T) (hJ : ∀ M, 𝒵 M → Function.Bijective (Φ.map : (J ⟶ M) → _))
    (hs : ∀ M, 𝒵 M → Function.Surjective (Φ.map : (G' ⟶ M) → _))
    (hτ : ∀ M, 𝒵 M → Function.Surjective fun φ : T ⟶ Φ.obj M => τ ≫ φ) : IsPure 𝒵 R J := by
  obtain ⟨τ', hτ'⟩ := (hJ G' hG').2 (τ ≫ i.inv)
  refine ⟨G, G', γ, τ', hG, hG', hR, hγ, fun M hM f => ?_⟩
  obtain ⟨g, hg⟩ := hτ M hM (Φ.map f)
  obtain ⟨g', hg'⟩ := hs M hM (i.hom ≫ g)
  simp only at hg
  exact ⟨g', (hJ M hM).1 (by simp [hτ', hg', hg])⟩

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k} {S O : Set P.obj}
  (hcut : CutOut P S O) {V : Set P.obj} (hV : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ V → b ∈ V)

include hcut hV

/-- **The part of a crystal supported in a locus** vanishes where the crystal does. -/
theorem mem_zeroCrystals_of_bijective {J N : HoCrystals P} (hJ : J.as.as ∈ zeroCrystals P V)
    {ν : N ⟶ J} (hN : N.as.as ∈ zeroCrystals P O)
    (hν : ∀ M : HoCrystals P, M.as.as ∈ zeroCrystals P O →
      Function.Bijective fun g : M ⟶ N => g ≫ ν) : N.as.as ∈ zeroCrystals P V := by
  obtain ⟨N', ν', hN', hν', hpt⟩ := Tori.exists_part (𝟙 P.deRham) hcut J
  have hN₀ : Tori.AcyclicOver (𝟙 P.deRham) O N := fun y hy n =>
    homologyVanishes_of_mem_zeroCrystals hN hy n
  obtain ⟨a, ha⟩ := (hν N' (Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _
    fun y hy n => hN' y hy n)).2 ν'
  obtain ⟨b, hb⟩ := (hN₀.bijective_map hcut N').2
    ((Tori.restrictTo (𝟙 P.deRham) hcut).map ν ≫ inv ((Tori.restrictTo (𝟙 P.deRham) hcut).map ν'))
  have hb' : b ≫ ν' = ν := (hN₀.bijective_map hcut J).1
    (((Tori.restrictTo (𝟙 P.deRham) hcut).map_comp b ν').trans
      ((congrArg (· ≫ (Tori.restrictTo (𝟙 P.deRham) hcut).map ν') hb).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
          (Category.comp_id _)))))
  have hba : b ≫ a = 𝟙 N := (hν N hN).1 ((Category.assoc b a ν).trans
    ((congrArg (b ≫ ·) ha).trans (hb'.trans (Category.id_comp ν).symm)))
  refine Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy n =>
    forall_valueTuple_of_retract (F := N.as.as) (F' := N'.as.as) ⟨b, a, hba⟩ y
      (fun M => M.HomologyVanishes n) (fun g g' hg hN => hN.of_maps g g' hg) ?_
  exact hcut.homologyVanishes_of_subset (𝟙 P.deRham) N'.as.as
    (Q := Kashiwara.deRhamSet P V)
    (fun _ _ g hc => hV (nerve.homEquiv (g.map (ClassicalPrestack.deRhamPoints P))) hc)
    (fun z hz hzS m => (hpt z hzS m).2 (homologyVanishes_of_mem_zeroCrystals hJ hz m))
    (fun z _ hzO m => hN' z hzO m) hy n

omit hV in
/-- **The supported part of a crystal** has the same pullback along morphisms to the locus. -/
theorem isIso_hoPullback_map_of_mem {E : ClassicalPrestack k}
    (Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory) (hΦ : ∀ b, IsReduced (E.p.obj b) → Φ.obj b ∈ S)
    {J N : HoCrystals P} {ν : N ⟶ J} (hν : ∀ M : HoCrystals P, M.as.as ∈ zeroCrystals P O →
      Function.Bijective fun g : M ⟶ N => g ≫ ν) : IsIso ((hoPullback Φ).map ν) := by
  let ι := restrictPointsι P (Kashiwara.locusPoints S) Kashiwara.locusPoints_of_hom
  have hι : CoversLocus ι S :=
    ⟨fun b hb => b.property _ (𝟙 _) hb, fun a ha hred => by
      exact coversLocus_restrictPointsι (L := Kashiwara.locusPoints S)
        Kashiwara.locusPoints_of_hom |>.exists_smooth a ((hcut.locusPoints_iff hred).2 ha) hred⟩
  have := hι.isIso_hoPullback_map hcut (fun _ _ _ =>
    ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩) hν
  have h : hoPullback Φ = hoPullback ι ⋙ hoPullback (hcut.toLocusPoints Φ hΦ) :=
    (hoPullback_comp (hcut.toLocusPoints Φ hΦ) ι).symm
  rw [h]
  exact inferInstanceAs (IsIso ((hoPullback (hcut.toLocusPoints Φ hΦ)).map ((hoPullback ι).map ν)))

omit hV in
/-- **Crystals supported in a locus** vanish over every complementary one. -/
theorem mem_zeroCrystals_of_cutOut {S' O' : Set P.obj} (hcut' : CutOut P S' O')
    (hS : ∀ a, IsReduced (P.p.obj a) → a ∈ S → a ∈ S')
    {x : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (hx : x ∈ zeroCrystals P O) :
    x ∈ zeroCrystals P O' := by
  obtain ⟨N, -, hN, -, hpt⟩ := Tori.exists_part (𝟙 P.deRham) hcut' (hoObj x)
  exact Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy n =>
    hcut.homologyVanishes_of_subset (𝟙 P.deRham) x (Q := Kashiwara.deRhamSet P O')
      hcut'.deRhamSet_open_closed
      (fun z hz hzS m => (hpt z (hS _ (Kashiwara.isReduced_obj_classicalPointAt z) hzS) m).1
        (hN z hz m))
      (fun z _ hzO m => homologyVanishes_of_mem_zeroCrystals hx hzO m) hy n

omit hcut hV in
/-- Shifts of crystals that vanish over a set of points do. -/
theorem mem_zeroCrystals_of_isShift {n : ℤ} {x y : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : IsShift _ n x y) (hx : x ∈ zeroCrystals P O) : y ∈ zeroCrystals P O := by
  refine Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun z hz m => ?_
  have h' := valueVanishes_iff_of_isShift P n h z m
  unfold ValueVanishes at h'
  rw [tupleOf_sectionValue, tupleOf_sectionValue] at h'
  exact h'.2 (homologyVanishes_of_mem_zeroCrystals hx hz _)

attribute [local instance] preadditiveCrystals

omit hcut hV in
/-- Crystals whose endomorphisms are seen in a negated crystal are negated. -/
theorem negatedCrystals_of_injective {c : CatCenter (HoCrystals P)} {G J : HoCrystals P}
    (hJ : negatedCrystals c J) {γ : G ⟶ J} (hγ : Function.Injective fun g : G ⟶ G => g ≫ γ) :
    negatedCrystals c G := hγ (by
  have h₁ : c.app G ≫ γ = γ ≫ c.app J := (c.naturality γ).symm
  have h₂ : c.app J = -𝟙 _ := hJ
  simp only [h₁, h₂, Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id,
    Category.id_comp])

variable {β : P.baseCenter} (hβ : β * β = 1) {E D : ClassicalPrestack k}
  (s : E.toBasedCategory ⥤ᵇ P.toBasedCategory)
  (hs : ∀ {M N : HoCrystals P}, M.as.as ∈ zeroCrystals P V → negatedCrystals (P.hoCentre β) M →
    negatedCrystals (P.hoCentre β) N → Function.Bijective ((hoPullback s).map : (M ⟶ N) → _))
  (d : D.toBasedCategory ⥤ᵇ E.toBasedCategory) (hd : CoversLocus d (s.obj ⁻¹' S))
  (hff : ∀ a b : D.obj, IsReduced (D.p.obj b) →
    Function.Bijective (d.map : (a ⟶ b) → (d.obj a ⟶ d.obj b)))

include hβ hs hd hff

/-- **Pure crystals are seen along a section.** -/
theorem isPure_of_hoPullback {J : HoCrystals P} (hJV : J.as.as ∈ zeroCrystals P V)
    (hJ : negatedCrystals (P.hoCentre β) J) {n : ℕ} {T : HoCrystals E}
    (τ : (hoPullback s).obj J ⟶ T) (hT : T.as.as ∈ zeroCrystals E (s.obj ⁻¹' O))
    (hTn : IsShift (QCoh D.deRham : SSet.{u + 1}) n
      ((hoPullback d).obj ((hoPullback s).obj J)).as.as ((hoPullback d).obj T).as.as)
    (hτ : ∀ N : HoCrystals E, N.as.as ∈ zeroCrystals E (s.obj ⁻¹' O) →
      Function.Surjective fun φ : T ⟶ N => τ ≫ φ) :
    IsPure (negatedCrystalsOff (P.hoCentre β) O)
      (fun G G' => IsShift (QCoh P.deRham : SSet.{u + 1}) n G.as.as G'.as.as) J := by
  have hst := isStableCategory_qcoh P.deRham
  have hstD := isStableCategory_qcoh D.deRham
  have := hst.quasicategory
  -- the part supported on the locus
  obtain ⟨G, γ, hGO, hγ⟩ := exists_supportedCrystal hcut J
  have hG := negatedCrystals_of_injective hJ (hγ G hGO).1
  have hGV := mem_zeroCrystals_of_bijective hcut hV hJV hGO hγ
  -- its shift
  obtain ⟨G', hG'⟩ := DerivedFoundations.exists_isShift hst n G.as.as
  have hGG' : IsShift (QCoh P.deRham : SSet.{u + 1}) n G.as.as G' := (hG' G').2 ⟨Iso.refl _⟩
  have hG'n : negatedCrystals (P.hoCentre β) (hoObj G') := negatedCrystals_of_isShift hβ hGG' hG
  -- it is the target of the map below
  have hds : hoPullback (d.comp s) = hoPullback s ⋙ hoPullback d := (hoPullback_comp d s).symm
  have hiso := isIso_hoPullback_map_of_mem hcut (d.comp s) (fun b hb => hd.mem b hb) hγ
  rw [hds] at hiso
  have h₁ : IsShift (QCoh D.deRham : SSet.{u + 1}) n
      ((hoPullback d).obj ((hoPullback s).obj G)).as.as
      ((hoPullback d).obj ((hoPullback s).obj (hoObj G'))).as.as :=
    (hGG'.map (F := dmodPullback s) fun _ _ => isSuspension_underlyingPullback _).map
      (F := dmodPullback d) fun _ _ => isSuspension_underlyingPullback _
  have h₂ := h₁.of_iso hstD (@asIso _ _ _ _ _ hiso) (Iso.refl _)
  obtain ⟨y, hy⟩ := DerivedFoundations.exists_isShift hstD n
    ((hoPullback d).obj ((hoPullback s).obj J)).as.as
  obtain ⟨i⟩ := Kashiwara.nonempty_iso_of_bijective_map (hoPullback d)
    (M := (hoPullback s).obj (hoObj G')) (N := T)
    (fun X => hd.bijective_hoPullback_map hff (hcut.preimage s)
      (mem_zeroCrystals_hoPullback s (mem_zeroCrystals_of_isShift hGG' hGO)))
    (fun X => hd.bijective_hoPullback_map hff (hcut.preimage s) hT)
    (((hy _).1 h₂).some.symm ≪≫ ((hy _).1 hTn).some)
  exact isPure_of_functor (hoPullback s) ⟨hG, hGO⟩ ⟨hG'n, mem_zeroCrystals_of_isShift hGG' hGO⟩ hGG'
    (fun M hM => hγ M hM.2) i τ (fun M hM => hs hJV hJ hM.1)
    (fun M hM => (hs (mem_zeroCrystals_of_isShift hGG' hGV) hG'n hM.1).2)
    fun M hM => hτ _ (mem_zeroCrystals_hoPullback s hM.2)

end SatakeTheory

end
