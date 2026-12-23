/-
Derived pushforward along a projection is right adjoint to derived pullback.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Pushforward
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackFree
import Canon.Lemmas.StatementNotions.EquivariantSheaf.PushforwardAdjunction.ChartResolution
import Canon.Lemmas.StatementNotions.EquivariantSheaf.PushforwardAdjunction.PushforwardModules

/-!
# Derived pushforward along a projection is right adjoint to derived pullback

Let the opens of `X` be the intersections of finitely many charts.  The pushforward along
`X × Y ⟶ Y` of the restriction of a module to the intersections with the charts in a non-empty set
`S` is the module of sections over `S`.  So the alternating Čech complexes that define the derived
pushforward compute the right adjoint of the derived pullback.

## Main definitions

* `FurtherTheory.EquivariantSheaf.derivedPullbackSndAdjunction`: the adjunction.
-/

open CategoryTheory CategoryTheory.Linear Limits TensorProduct AlgebraicGeometry

open AlgebraicGeometry.GradedRingDiagram

noncomputable section

namespace FurtherTheory.PushforwardAdjunction

section

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} (M : (X.prod Y).Modules)

theorem map_siteHom_map_siteHom {U U' U'' : P} (h : U ≤ U') (h' : U' ≤ U'') {A B D : Y.Site}
    (f : A ⟶ B) (g : B ⟶ D) (x : M.obj.obj (siteAt X Y U A)) :
    M.obj.map (siteHom h' g) (M.obj.map (siteHom h f) x) =
      M.obj.map (siteHom (h.trans h') (f ≫ g)) x := by
  rw [← siteHom_comp h h' f g, M.obj.map_comp]
  rfl

end

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}

/-- The intersection of a chart open with further charts. -/
abbrev joinPos (S : Finset ι) (U : {s : Finset ι // s.Nonempty}) : {s : Finset ι // s.Nonempty} :=
  ⟨S ∪ U.1, U.2.inr⟩

omit [Fintype ι] [Nonempty ι] in
theorem shrink_map_siteHom (S : Finset ι) {U U' : {s : Finset ι // s.Nonempty}} (h : U ≤ U')
    {A B : Y.Site} (f : A ⟶ B) :
    (shrink (X := X.prod Y) (joinCharts S) (monotone_joinCharts S) (le_joinCharts S)).map
        (siteHom h f) =
      siteHom (show joinPos S U ≤ joinPos S U' from Finset.union_subset_union_right h) f := by
  refine Subtype.ext ?_
  show (X.prod Y).res _ (PullbackExternal.tmulFn (U := (U', B.pos)) (1 : X.ring U') f.1) =
    PullbackExternal.tmulFn (U := (joinPos S U', B.pos)) (1 : X.ring (joinPos S U')) f.1
  rw [res_tmulFn X (show U' ≤ joinPos S U' from Finset.subset_union_right) (le_refl B.pos), map_one,
    Y.res_self]

/-- The restrictions of a module to the intersections with the charts in `S`. -/
abbrev chartAt (M : (X.prod Y).Modules) (S : Finset ι) : (X.prod Y).Modules :=
  ((chartSystem X Y).obj M).obj S

omit [Fintype ι] [Nonempty ι] in
theorem chartAt_map_siteHom (M : (X.prod Y).Modules) (S : Finset ι)
    {U U' : {s : Finset ι // s.Nonempty}} (h : U ≤ U') {A B : Y.Site} (f : A ⟶ B)
    (x : M.obj.obj (siteAt X Y (joinPos S U) A)) :
    (chartAt M S).obj.map (siteHom h f) x = M.obj.map
      (siteHom (show joinPos S U ≤ joinPos S U' from Finset.union_subset_union_right h) f) x :=
  congrArg (fun g => M.obj.map g x) (shrink_map_siteHom S h f)

omit [Fintype ι] [Nonempty ι] in
theorem chartSystem_map_app (M : (X.prod Y).Modules) {S T : Finset ι} (h : S ⟶ T)
    (U : {s : Finset ι // s.Nonempty}) (A : Y.Site)
    (x : M.obj.obj (siteAt X Y (joinPos S U) A)) :
    (((chartSystem X Y).obj M).map h).hom.app (siteAt X Y U A) x = M.obj.map
      (siteHom (show joinPos S U ≤ joinPos T U from Finset.union_subset_union_left (leOfHom h))
        (𝟙 A)) x :=
  congrArg (fun g => M.obj.map g x) <| Subtype.ext <|
    (map_one ((X.prod Y).res (le_joinCharts T (U, A.pos)))).trans Algebra.TensorProduct.one_def

omit [LinearOrder ι] in
theorem chartPos_le_joinPos [DecidableEq ι] {S : Finset ι} (hS : S.Nonempty)
    (U : {s : Finset ι // s.Nonempty}) :
    chartPos S ≤ (⟨S ∪ U.1, U.2.inr⟩ : {s : Finset ι // s.Nonempty}) := by
  rw [chartPos_of_nonempty hS]
  exact Finset.subset_union_left

open scoped Classical in
/-- Sections over the charts in `S`, restricted to an intersection with an open. -/
def spread (M : (X.prod Y).Modules) (S : Finset ι) (A : Y.Site)
    (U : {s : Finset ι // s.Nonempty}) :
    (sndObj chartPos M S).obj.obj A →ₗ[ℂ] M.obj.obj (siteAt X Y (joinPos S U) A) :=
  if hS : S.Nonempty then
    (M.obj.map (siteHom (chartPos_le_joinPos hS U) (𝟙 A))).hom ∘ₗ LinearMap.proj ⟨hS⟩
  else 0

theorem spread_of_nonempty (M : (X.prod Y).Modules) {S : Finset ι} (hS : S.Nonempty) (A : Y.Site)
    (U : {s : Finset ι // s.Nonempty}) (m : (sndObj chartPos M S).obj.obj A) :
    spread M S A U m = M.obj.map (siteHom (chartPos_le_joinPos hS U) (𝟙 A)) (sndAt m hS) := by
  rw [spread, dif_pos hS]
  rfl

theorem spread_of_empty (M : (X.prod Y).Modules) {S : Finset ι} (hS : ¬S.Nonempty) (A : Y.Site)
    (U : {s : Finset ι // s.Nonempty}) : spread M S A U = 0 :=
  dif_neg hS

/-- Sections over the charts in `S` as compatible sections over the intersections with all opens. -/
def sndToPushforwardApp (M : (X.prod Y).Modules) (S : Finset ι) :
    sndObj chartPos M S ⟶ (pushforwardSnd X Y).obj (chartAt M S) :=
  ObjectProperty.homMk
    { app := fun A => ModuleCat.ofHom <| (LinearMap.pi (spread M S A)).codRestrict
        (compatibleSections (chartAt M S) A) fun m U U' h => by
          refine (chartAt_map_siteHom M S h (𝟙 A) _).trans ?_
          show M.obj.map _ (spread M S A U m) = spread M S A U' m
          by_cases hS : S.Nonempty
          · rw [spread_of_nonempty M hS, spread_of_nonempty M hS, map_siteHom_map_siteHom,
              Category.comp_id]
          · rw [spread_of_empty M hS, spread_of_empty M hS]
            exact map_zero _
      naturality := fun A B f => ModuleCat.hom_ext <| LinearMap.ext fun m => Subtype.ext <|
        funext fun U => by
          refine Eq.trans ?_ (chartAt_map_siteHom M S le_rfl f _).symm
          show spread M S B U ((sndObj chartPos M S).obj.map f m) =
            M.obj.map _ (spread M S A U m)
          by_cases hS : S.Nonempty
          · rw [spread_of_nonempty M hS, spread_of_nonempty M hS, map_siteHom_map_siteHom,
              Category.id_comp]
            refine (map_siteHom_map_siteHom M le_rfl _ f (𝟙 B) (sndAt m hS)).trans ?_
            rw [Category.comp_id]
          · rw [spread_of_empty M hS, spread_of_empty M hS]
            exact (map_zero _).symm }

theorem isIso_sndToPushforwardApp (M : (X.prod Y).Modules) {S : Finset ι} (hS : S.Nonempty) :
    IsIso (sndToPushforwardApp M S) :=
  isIso_of_evalAt _ fun A => (ConcreteCategory.isIso_iff_bijective _).2 <| by
    have hle : joinPos S (chartPos S) ≤ chartPos S := by
      rw [chartPos_of_nonempty hS]
      exact (Finset.union_self S).le
    refine ⟨fun m m' h => sndAt_ext fun _ => ?_, fun n => ?_⟩
    · have e : spread M S A (chartPos S) m = spread M S A (chartPos S) m' :=
        congrFun (congrArg Subtype.val h) (chartPos S)
      rw [spread_of_nonempty M hS, spread_of_nonempty M hS] at e
      have := congrArg (M.obj.map (siteHom hle (𝟙 A))) e
      rw [map_siteHom_map_siteHom, map_siteHom_map_siteHom, Category.comp_id, siteHom_id,
        M.obj.map_id] at this
      exact this
    · change compatibleSections (chartAt M S) A at n
      let m : (sndObj chartPos M S).obj.obj A :=
        fun _ => M.obj.map (siteHom hle (𝟙 A)) (n.1 (chartPos S))
      refine ⟨m, Subtype.ext (funext fun U => ?_)⟩
      show spread M S A U m = n.1 U
      rw [spread_of_nonempty M hS]
      refine (map_siteHom_map_siteHom M hle _ (𝟙 A) (𝟙 A) (n.1 (chartPos S))).trans ?_
      have hW : joinPos S (joinPos S U) ≤ joinPos S U :=
        Finset.union_subset Finset.subset_union_left le_rfl
      have hS' : joinPos S (chartPos S) ≤ joinPos S (joinPos S U) :=
        Finset.union_subset_union_right (chartPos_le_joinPos hS U)
      have hU : U ≤ joinPos S U := Finset.subset_union_right
      have h₁ := (chartAt_map_siteHom M S (chartPos_le_joinPos hS U) (𝟙 A) _).symm.trans
        (n.2 _ _ (chartPos_le_joinPos hS U))
      have h₂ := (chartAt_map_siteHom M S hU (𝟙 A) _).symm.trans (n.2 _ _ hU)
      refine (map_siteHom_map_siteHom M hS' hW (𝟙 A) (𝟙 A) (n.1 (chartPos S))).symm.trans ?_
      refine (congrArg (M.obj.map (siteHom hW (𝟙 A))) (h₁.trans h₂.symm)).trans ?_
      refine (map_siteHom_map_siteHom M (Finset.union_subset_union_right hU) hW (𝟙 A) (𝟙 A)
        (n.1 U)).trans ?_
      rw [Category.comp_id, siteHom_id, M.obj.map_id]
      rfl

theorem spread_sndTrans (M : (X.prod Y).Modules) {S T : Finset ι} (h : S ⊆ T) (A : Y.Site)
    (U : {s : Finset ι // s.Nonempty}) (m : (sndObj chartPos M S).obj.obj A) :
    spread M T A U ((sndTrans chartPos (fun hS h => chartPos_mono hS h) M h).hom.app A m) =
      M.obj.map (siteHom (show joinPos S U ≤ joinPos T U from Finset.union_subset_union_left h)
        (𝟙 A)) (spread M S A U m) := by
  by_cases hS : S.Nonempty
  · have hT : T.Nonempty := hS.mono h
    rw [spread_of_nonempty M hT, spread_of_nonempty M hS, sndTrans_apply chartPos _ M _ hS hT,
      map_siteHom_map_siteHom, map_siteHom_map_siteHom]
  · rw [spread_of_empty M hS, LinearMap.zero_apply, map_zero]
    by_cases hT : T.Nonempty
    · rw [spread_of_nonempty M hT, sndTrans_apply_of_empty chartPos _ M _ hS hT, map_zero]
    · rw [spread_of_empty M hT, LinearMap.zero_apply]

theorem spread_sndMap {M N : (X.prod Y).Modules} (φ : M ⟶ N) (S : Finset ι) (A : Y.Site)
    (U : {s : Finset ι // s.Nonempty}) (m : (sndObj chartPos M S).obj.obj A) :
    spread N S A U ((sndMap chartPos φ S).hom.app A m) =
      φ.hom.app (siteAt X Y (joinPos S U) A) (spread M S A U m) := by
  by_cases hS : S.Nonempty
  · rw [spread_of_nonempty M hS, spread_of_nonempty N hS]
    exact (app_map φ _ (sndAt m hS)).symm
  · rw [spread_of_empty M hS, spread_of_empty N hS]
    exact (map_zero _).symm

/-- The comparison of sections over charts with pushforwards of restrictions to charts. -/
def sndToPushforward : sndSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) ⟶
    chartSystem X Y ⋙ (Functor.whiskeringRight (Finset ι) _ _).obj (pushforwardSnd X Y) where
  app M :=
    { app := sndToPushforwardApp M
      naturality := fun _ _ h => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun A =>
        ModuleCat.hom_ext <| LinearMap.ext fun m => Subtype.ext <| funext fun U =>
          (spread_sndTrans M (leOfHom h) A U m).trans (chartSystem_map_app M h U A _).symm }
  naturality _ _ φ := NatTrans.ext <| funext fun S => ObjectProperty.hom_ext _ <|
    NatTrans.ext <| funext fun A => ModuleCat.hom_ext <| LinearMap.ext fun m => Subtype.ext <|
      funext fun U => spread_sndMap φ S A U m

variable (X Y) in
/-- **Derived pushforward along a projection is right adjoint to derived pullback.** -/
def _root_.FurtherTheory.EquivariantSheaf.derivedPullbackSndAdjunction :
    derivedPullback (Map.snd X Y) ⊣ derivedPushforwardSnd X Y :=
  (derivedAdjunction (Φ := chartSystem X Y) (chartUnit X Y) sndToPushforward
    (fun M _ hS => isIso_sndToPushforwardApp M hS) (pullbackSndAdjunction X Y)
    quasiIso_resolve_chartSystem
    fun _ hS => hS.imp fun _ hj M S => isIso_chartSystem_map_of_mem M hj S).ofNatIsoLeft
      (derivedPullbackIsoTensor (Map.snd X Y)).symm

end FurtherTheory.PushforwardAdjunction

end
