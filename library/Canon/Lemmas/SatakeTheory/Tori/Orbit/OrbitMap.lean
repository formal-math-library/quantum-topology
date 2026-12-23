import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.ModuleUnit.ConstantSection
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.ColourTransport
import Canon.Lemmas.SatakeTheory.Tori.Orbit.IntoSections

/-!
# The orbit of an object of a module

Let a family over operators have colours and a module.  Over colours beside the module without
labels, where nothing acts on the module, its objects are pairs of colours and an object of the
module, so a fixed object `y` of the module stands beside all colours.  When the colours then act,
this gives the orbit map `V ↦ V · y`, a map of families that keeps coCartesian edges.

See more: Lurie, *Higher algebra*, Section 4.8.4.

## Main results

* `SatakeTheory.isEquivalence_lift_colours`: the pairs.
* `SatakeTheory.exists_constantModule`: the colours beside a fixed object of the module.
* `SatakeTheory.exists_orbit`: the orbit map.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsTheory

namespace SatakeTheory

variable {O C : Type u} [Category.{0} O] [Category.{0} C] {A : O ⥤ C} {J : C ⥤ O} {m : O}
  {E R M : SSet.{u}} {q : E ⟶ nerve O} {r : R ⟶ nerve C} {col : E ⟶ R} {a : M ⟶ E}
  {b : M ⟶ nerve C}

section Pairs

variable (hcol : col ≫ r = q ≫ nerveMap A) (hJ : J ⋙ A = 𝟭 C)
  {δ : J ⟶ (Functor.const C).obj m} (hq : IsCoCartesianFibration q)
  (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
  (sq : IsPullback a b q (nerveMap J)) {H : M ⊗ Δ[1] ⟶ E}
  (hH : H ≫ q = b ▷ Δ[1] ≫ InfinityCat.nerveHomotopy δ) (hH₀ : ι₀ ≫ H = a)
  {F : M ⟶ (fibre q (nerveEquiv.symm m) : SSet.{u})} (hH₁ : ι₁ ≫ H = F ≫ (fibre q _).ι)
  (hHe : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k)
    (𝟙 Δ[1]) ≫ H)))

include hcol hJ sq in
/-- Colours and module object lie over the colours. -/
theorem lift_colours_comp :
    CartesianMonoidalCategory.lift (a ≫ col) F ≫ fst R _ ≫ r = b := by
  rw [lift_fst_assoc, Category.assoc, hcol, reassoc_of% sq.w]
  exact congrArg (b ≫ nerveMap ·) hJ

include hq hcc sq hH₀ hH₁ hHe in
/-- CoCartesian edges go to pairs of a coCartesian edge of colours and an invertible edge. -/
theorem isCoCartesianEdge_lift_colours {e : M _⦋1⦌} (he : IsCoCartesianEdge b e) :
    IsCoCartesianEdge (fst R _ ≫ r)
      ((CartesianMonoidalCategory.lift (a ≫ col) F).app _ e) := by
  have := hq.1
  have : Quasicategory E := quasicategory_of_innerFibration q
  have := quasicategory_fibre q (nerveEquiv.symm m)
  have he' : IsCoCartesianEdge q (a.app _ e) := hq.isCoCartesianEdge_app_of_isPullback sq he
  refine SectionKan.isCoCartesianEdge_fst_comp (hcc _ he') ?_
  have hend := isCoCartesianEdge_app_end hq.1 H e (by rwa [hH₀]) hHe
  rw [hH₁] at hend
  have hy : q.app _ (F.app _ e).1 = (nerve O).σ 0 (nerveEquiv.symm m) :=
    congrArg (fun φ => φ.app (op ⦋1⦌) (F.app _ e)) (fibre_ι_comp q (nerveEquiv.symm m))
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_of_degenerate (p := q) hend hy
  obtain ⟨y', hy', hi⟩ := exists_invertible_fibre_edge (q := q) (s := nerveEquiv.symm m)
    (f := Edge.mk' (F.app _ e).1)
    ((isInvertibleEdge_iff_edge (Edge.mk' (F.app _ e).1)).2 ⟨I.ofEq rfl⟩) hy
  obtain ⟨I'⟩ := hi.nonempty_invStruct
  obtain rfl : y' = F.app _ e := Subtype.ext hy'
  exact ⟨I'.ofEq rfl⟩

include hJ hq hcc sq hH hH₀ hH₁ hHe in
/-- **The objects over colours beside a fixed module colour are pairs** of colours and an object of
the module, by transport along an operation that forgets the colours. -/
theorem isEquivalence_lift_colours (hr : IsCoCartesianFibration r)
    (hid : ∀ c : C, ∃ F : (fibre q (nerveEquiv.symm (J.obj c)) : SSet.{u}) ⟶
        fibre q (nerveEquiv.symm m), IsAssociatedFunctor q (nerve.edgeMk (δ.app c)) F ∧
      IsEquivalence (CartesianMonoidalCategory.lift (colourMap hcol _) F)) :
    IsEquivalence (CartesianMonoidalCategory.lift (a ≫ col) F) := by
  have := hq.1
  have := hr.1
  have := quasicategory_fibre q (nerveEquiv.symm m)
  let N₀ := (fibre q (nerveEquiv.symm m) : SSet.{u})
  let Θ := CartesianMonoidalCategory.lift (a ≫ col) F
  have hΘ : Θ ≫ fst R N₀ ≫ r = b := lift_colours_comp hcol hJ sq
  have sq' : IsPullback a (Θ ≫ fst R N₀ ≫ r) q (nerveMap J) := hΘ.symm ▸ sq
  refine isEquivalence_of_fibrewise (q := fst R N₀ ≫ r)
    (SectionKan.isCoCartesianFibration_fst_comp hr) (.of_isPullback sq' hq)
    (fun e he => isCoCartesianEdge_lift_colours hq hcc sq hH₀ hH₁ hHe
      ((congrArg (IsCoCartesianEdge · e) hΘ).mp he)) fun c => ?_
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective c
  obtain ⟨eM, heM⟩ := exists_fibre_iso_of_isPullback sq'
    (show (nerveMap J).app (op ⦋0⦌) (nerveEquiv.symm c) = nerveEquiv.symm (J.obj c) from
      ComposableArrows.ext₀ rfl)
  obtain ⟨Fc, hFc, hEc⟩ := hid c
  have hc : (nerveMap A).app (op ⦋0⦌) (nerveEquiv.symm (J.obj c)) = nerveEquiv.symm c :=
    ComposableArrows.ext₀ (show A.obj (J.obj c) = c from Functor.congr_obj hJ c)
  obtain ⟨eR, heR⟩ : ∃ e : (fibre r ((nerveMap A).app _ (nerveEquiv.symm (J.obj c))) : SSet.{u}) ≅
      fibre r (nerveEquiv.symm c), e.hom ≫ (fibre r _).ι = (fibre r _).ι := by
    rw [hc]
    exact ⟨Iso.refl _, Category.id_comp _⟩
  let e := SectionKan.fibreFstCompIso r N₀ (nerveEquiv.symm c) ≪≫ whiskerRightIso eR.symm N₀
  let ψ := fibreMap Θ (rfl : Θ ≫ fst _ N₀ ≫ r = _) (nerveEquiv.symm c) ≫ e.hom
  let ι := (fibre (Θ ≫ fst _ N₀ ≫ r) (nerveEquiv.symm c)).ι
  have heR' : eR.inv ≫ (fibre r _).ι = (fibre r _).ι := by rw [← heR, Iso.inv_hom_id_assoc]
  have h₁ : ψ ≫ fst _ _ = eM.hom ≫ colourMap hcol _ := by
    rw [← cancel_mono (fibre r _).ι]
    simp only [ψ, e, Category.assoc, Iso.trans_hom, whiskerRightIso_hom, whiskerRight_fst_assoc,
      Iso.symm_hom, heR']
    refine (SectionKan.fibreMap_lift_fst r (a ≫ col) F (nerveEquiv.symm c)).trans ?_
    exact ((congrArg (eM.hom ≫ ·) (colourMap_ι hcol _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ col) heM).trans (Category.assoc _ _ _)))).symm
  have h₂ : ψ ≫ snd _ _ = ι ≫ F := by
    simp only [ψ, e, Category.assoc, Iso.trans_hom, whiskerRightIso_hom, whiskerRight_snd]
    exact SectionKan.fibreMap_lift_snd r (a ≫ col) F (nerveEquiv.symm c)
  have h₃ : AreNaturallyEquivalent (eM.hom ≫ Fc) (ι ≫ F) := by
    obtain ⟨g, hg, hg₀, hg₁⟩ := hFc
    refine hq.areNaturallyEquivalent_transport (nerve.edgeMk (δ.app c))
      (h := eM.hom ▷ Δ[1] ≫ g) (h' := ι ▷ Δ[1] ≫ H) ⟨?_, fun z => ?_⟩ ⟨?_, fun z => ?_⟩
      ?_ ?_ ?_
    · rw [Category.assoc, hg.1, whiskerRight_snd_assoc]
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hg.2 _
    · rw [Category.assoc, hH, ← comp_whiskerRight_assoc]
      refine (congrArg (fun φ => φ ▷ Δ[1] ≫ InfinityCat.nerveHomotopy δ)
        ((congrArg (ι ≫ ·) hΘ.symm).trans (fibre_ι_comp _ _))).trans
          (const_whiskerRight_nerveHomotopy _ _ _)
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hHe _
    · rw [ι₀_comp_assoc, ι₀_comp_assoc, hg₀, hH₀, heM]
    · rw [ι₁_comp_assoc, hg₁, Category.assoc]
    · rw [ι₁_comp_assoc, hH₁, Category.assoc]
      rfl
  have hψ : AreNaturallyEquivalent
      (eM.hom ≫ CartesianMonoidalCategory.lift (colourMap hcol _) Fc) ψ := by
    rw [show ψ = CartesianMonoidalCategory.lift (ψ ≫ fst _ _) (ψ ≫ snd _ _) by
      rw [← comp_lift, lift_fst_snd, Category.comp_id], h₁, h₂, comp_lift]
    exact h₃.lift _
  have hψe : IsEquivalence ψ :=
    ((hEc.iso_comp_iso eM (Iso.refl _)).of_areNaturallyEquivalent (by simpa using hψ))
  simpa [ψ] using hψe.iso_comp_iso (Iso.refl _) e.symm

end Pairs

/-- **The colours beside a fixed object of the module**: a map of families that keeps coCartesian
edges, gives the colours back and has the fixed object as its value along the operation that
forgets the colours. -/
theorem exists_constantModule (hcol : col ≫ r = q ≫ nerveMap A) (hJ : J ⋙ A = 𝟭 C)
    (δ : J ⟶ (Functor.const C).obj m) (hq : IsCoCartesianFibration q)
    (hr : IsCoCartesianFibration r)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e))
    (hid : ∀ c : C, ∃ F : (fibre q (nerveEquiv.symm (J.obj c)) : SSet.{u}) ⟶
        fibre q (nerveEquiv.symm m), IsAssociatedFunctor q (nerve.edgeMk (δ.app c)) F ∧
      IsEquivalence (CartesianMonoidalCategory.lift (colourMap hcol _) F))
    (y : (fibre q (nerveEquiv.symm m) : SSet.{u}) _⦋0⦌) :
    ∃ T : R ⟶ E, T ≫ q = r ≫ nerveMap J ∧
      (∀ e, IsCoCartesianEdge r e → IsCoCartesianEdge q (T.app _ e)) ∧
      AreNaturallyEquivalentOver r (T ≫ col) (𝟙 R) ∧
      ∃ (H : R ⊗ Δ[1] ⟶ E) (g : R ⟶ (fibre q (nerveEquiv.symm m) : SSet.{u})),
        H ≫ q = r ▷ Δ[1] ≫ InfinityCat.nerveHomotopy δ ∧ ι₀ ≫ H = T ∧
        ι₁ ≫ H = g ≫ (fibre q _).ι ∧
        (∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv
          (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) ∧
        AreNaturallyEquivalent g (SSet.const y) := by
  have := hq.1
  have := hr.1
  have := quasicategory_fibre q (nerveEquiv.symm m)
  let N₀ := (fibre q (nerveEquiv.symm m) : SSet.{u})
  obtain ⟨M, a, b, sq⟩ : ∃ (M : SSet.{u}) (a : M ⟶ E) (b : M ⟶ nerve C),
    IsPullback a b q (nerveMap J) := ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  obtain ⟨H, hH, hH₀, hH₁, hHe, -⟩ := exists_transport_along hq δ a b sq.w
  obtain ⟨F, hF⟩ : ∃ F : M ⟶ N₀, ι₁ ≫ H = F ≫ (fibre q _).ι :=
    ⟨Subcomplex.lift (ι₁ ≫ H) (range_le_fibre _ _ _
      (hH₁.trans ((congrArg (b ≫ ·) (nerveMap_const m)).trans (comp_const _ _)))),
      (Subcomplex.lift_ι _ _).symm⟩
  have hΘ := lift_colours_comp (F := F) hcol hJ sq
  have hb : IsCoCartesianFibration b := .of_isPullback sq hq
  have hR : IsCoCartesianFibration (fst R N₀ ≫ r) := SectionKan.isCoCartesianFibration_fst_comp hr
  obtain ⟨-, -, G, hG, hGc, -, hGΘ⟩ := CatTransfer.exists_inverse_preserving hb hR
    ((isEquivalence_lift_colours hcol hJ hq hcc sq hH hH₀ hF hHe hr hid).isEquivalenceOver hb hR hΘ)
  let l : R ⟶ R ⊗ N₀ := CartesianMonoidalCategory.lift (𝟙 R) (SSet.const y)
  have hl := CatTransfer.areNaturallyEquivalentOver_comp_left l hGΘ
  have hlb : l ≫ G ≫ b = r := by rw [hG, lift_fst_assoc, Category.id_comp]
  refine ⟨l ≫ G ≫ a, ?_, fun e he => ?_, ?_, (l ≫ G) ▷ Δ[1] ≫ H, l ≫ G ≫ F, ?_, ?_, ?_,
    fun k => ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc G, ← Category.assoc l, hlb]
  · have hle : IsCoCartesianEdge (fst R N₀ ≫ r) (l.app _ e) := by
      refine SectionKan.isCoCartesianEdge_fst_comp he ?_
      obtain ⟨I⟩ : N₀.IsInvertibleEdge (N₀.σ 0 y) := ⟨(Edge.InvStruct.invStructId y).ofEq rfl⟩
      exact ⟨I.ofEq (yonedaEquiv_const_edge y).symm⟩
    exact hq.isCoCartesianEdge_app_of_isPullback sq (hGc _ hle)
  · have e₀ : (l ≫ G ≫ a) ≫ col =
        (l ≫ G ≫ CartesianMonoidalCategory.lift (a ≫ col) F) ≫ fst R N₀ := by
      simp only [Category.assoc]
      exact congrArg (fun φ => l ≫ G ≫ φ) (lift_fst _ _).symm
    have e₁ : 𝟙 R = (l ≫ 𝟙 (R ⊗ N₀)) ≫ fst R N₀ := by
      rw [Category.comp_id, lift_fst]
    rw [e₀, e₁]
    exact CatTransfer.areNaturallyEquivalentOver_comp_right (r := r) (fst R N₀) rfl hl
  · rw [Category.assoc, hH, ← comp_whiskerRight_assoc, Category.assoc, hlb]
  · rw [ι₀_comp_assoc, hH₀, Category.assoc]
  · rw [ι₁_comp_assoc, hF]
    simp only [Category.assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hHe _
  · have := hl.areNaturallyEquivalent.comp_right (snd R N₀)
    simpa [l] using this

variable {D : Type u} [Category.{0} D] {ν : D ⥤ C} {w : D ⥤ O} {R' E' : SSet.{u}} {aR : R' ⟶ R}
  {pR : R' ⟶ nerve D} {aE : E' ⟶ E} {pE : E' ⟶ nerve D}

/-- **The orbit map.**  When the colours `ν` act on the module by the transformation `h`, colours
beside a fixed object of the module go to their values on it; this keeps coCartesian edges. -/
theorem exists_orbit (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r) {T : R ⟶ E}
    (hT : T ≫ q = r ≫ nerveMap J)
    (hTc : ∀ e, IsCoCartesianEdge r e → IsCoCartesianEdge q (T.app _ e)) (h : ν ⋙ J ⟶ w)
    (sR : IsPullback aR pR r (nerveMap ν)) (sE : IsPullback aE pE q (nerveMap w)) :
    ∃ (P : R' ⟶ E') (K : R' ⊗ Δ[1] ⟶ E), P ≫ pE = pR ∧
      K ≫ q = pR ▷ Δ[1] ≫ InfinityCat.nerveHomotopy h ∧ ι₀ ≫ K = aR ≫ T ∧ ι₁ ≫ K = P ≫ aE ∧
      (∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ K))) ∧
      ∀ e, IsCoCartesianEdge pR e → IsCoCartesianEdge pE (P.app _ e) := by
  obtain ⟨K, hK, hK₀, hK₁, hKe, hKc⟩ := exists_transport_along hq h (aR ≫ T) pR
    (by rw [Category.assoc, hT, reassoc_of% sR.w]; rfl)
  have ha := sE.lift_fst _ _ hK₁
  refine ⟨sE.lift _ _ hK₁, K, sE.lift_snd _ _ _, hK, hK₀, ha.symm, hKe,
    fun e he => .of_isPullback sE ?_⟩
  have h' := hKc e (hTc _ (hr.isCoCartesianEdge_app_of_isPullback sR he))
  rwa [← ha] at h'

end SatakeTheory
