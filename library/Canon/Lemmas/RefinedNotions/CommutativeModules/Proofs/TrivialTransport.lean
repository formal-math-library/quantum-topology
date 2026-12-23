import Canon.Lemmas.InfinityCat.CommutativeModules.CoCartesianFamily
import Canon.Lemmas.InfinityCat.Proofs.ModulesBaseChange
import Canon.Lemmas.RefinedNotions.CommutativeModules.ConeApex
import Canon.Lemmas.RefinedNotions.CommutativeModules.FreeAction
import Canon.Lemmas.RefinedNotions.CommutativeModules.Proofs.TransportValues

/-!
# Transport from a trivial algebra is free

The transport of a module `M` along a map of algebras `A ⟶ B` is the realisation of the bar
construction of `B`, `A` and `M` (Lurie, *Higher algebra*, Theorem 4.5.3.1).  If `A` is trivial,
this consists of coCartesian edges, so the transport is the tensor product of `B` and `M`.

## Main results

* `InfinityCat.commutativeModulesOver.isCoCartesianEdge_pairToTop`: the end of the construction.
* `InfinityCat.commutativeModulesOver.hasFreeAction_of_isTransport`: the transport is free.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.SemiInertOver InfinityCat.LabelledSemiInert InfinityCat.MarkedPointed
open InfinityCat.commutativeModules InfinityCat.KanExtension InfinityCat.Operators AdditionalLemmas
  RefinedNotions
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- The classes of the edges of a triangle of a nerve compose. -/
theorem homMk_comp_homMk_of_nerve {J : Type u} [Category.{0} J] {X : SSet.{u}} (F : nerve J ⟶ X)
    {i j k : J} (a : i ⟶ j) (b : j ⟶ k) {x y z : X _⦋0⦌} {e : Edge x y} {e' : Edge y z}
    {e'' : Edge x z} (he : e.edge = F.app (op ⦋1⦌) (ComposableArrows.mk₁ a))
    (he' : e'.edge = F.app (op ⦋1⦌) (ComposableArrows.mk₁ b))
    (he'' : e''.edge = F.app (op ⦋1⦌) (ComposableArrows.mk₁ (a ≫ b))) :
    HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated =
      HomotopyCategory.homMk e''.toTruncated := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff a b (a ≫ b)).2 rfl
  exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (t.map F).simplex
    ((t.map F).d₂.trans he.symm) ((t.map F).d₀.trans he'.symm)
    ((t.map F).d₁.trans he''.symm)).toTruncated

namespace commutativeModulesOver

section

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [hq : IsSymmetricMonoidal q]
  {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
  (f : SSet.Edge A B) {e : (commutativeModules q) _⦋1⦌}
  {hech : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm (pointChain.{u} 1)}
  (halg : CommutativeModuleSimplex.algebra e = SSet.yonedaEquiv.symm f.edge)
  {F : nerve (LabelledSemiInert (pointChain.{u} 1)) ⟶ C}
  (hF : LabelledSemiInert.IsAdmissible q F)
  (hFG : nerveMap (LabelledSemiInert.ofSemiInert (pointChain.{u} 1)) ≫ F =
    CommutativeModuleSimplex.toNerve e hech)
  (hA : ∀ g, IsCoCartesianEdge q ((algebraSection q A).app (op ⦋1⦌) g))

include halg hF hFG hA in
/-- Over a trivial algebra the values at pairs are related by coCartesian edges. -/
theorem isCoCartesianEdge_pairLabel {a b : SemiInertOver pairChain.{u}} (g : a ⟶ b) :
    IsCoCartesianEdge q (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (pairLabel.map g))) := by
  let ι : InitialPart pairChain.{u} ⥤ SemiInertOver pairChain.{u} := ObjectProperty.ι _
  have hedge : ∀ {a b : InitialPart pairChain.{u}} (g : a ⟶ b),
      (nerveMap ι ≫ nerveMap pairLabel ≫ F).app (op ⦋1⦌) (nerve.edgeMk g).edge =
        F.app (op ⦋1⦌) (ComposableArrows.mk₁ (pairLabel.map g.hom)) := fun g ↦ by
    refine congrArg (F.app (op ⦋1⦌)) ?_
    exact (congrArg ((nerveMap pairLabel).app (op ⦋1⦌)) (nerveMap_app_mk₁ ι g)).trans
      (nerveMap_app_mk₁ pairLabel g.hom)
  have hl : ∀ a : SemiInertOver pairChain.{u}, lev a = 0 :=
    fun a ↦ Subsingleton.elim (α := Fin 1) _ _
  let g' : (⟨a, Or.inl (hl a)⟩ : InitialPart pairChain.{u}) ⟶ ⟨b, Or.inl (hl b)⟩ :=
    ObjectProperty.homMk g
  refine (congrArg (IsCoCartesianEdge q) (hedge g')).mp
    (isCoCartesianEdge_initialPart pairChain.{u} (H := nerveMap ι ≫ nerveMap pairLabel ≫ F) ?_
      (fun a b g _ hg ↦ ?_) (fun a b g ha hb ↦ ?_) _)
  · rw [Category.assoc, Category.assoc, hF.1]
    rfl
  · rw [hedge]
    exact hF.2 _ _ _ (isInertHom_pairLabel g.hom hg)
  · rw [hedge]
    refine (congrArg (IsCoCartesianEdge q) ((app_eq_algebraPart_of_isPure f halg hFG _
      (fun i ↦ ?_) fun i ↦ ?_).trans (algebraPart_app_of_lev _ 0 (edge_symm_app_zero f) _
        fun i ↦ ?_))).mpr (hA _)
    · fin_cases i
      exacts [isPure_pairLabel ha, isPure_pairLabel hb]
    · fin_cases i
      exacts [isNull_pairLabel ha, isNull_pairLabel hb]
    · fin_cases i <;> rfl

/-- The pair over the fold of its two points to the module at the end. -/
def pairToTop : pairLabel.obj (start pairChain.{u}) ⟶ top :=
  ⟨ObjectProperty.homMk
    { left := homOfLE (Fin.zero_le _)
      right := FinPtd.fold.{u} 2
      w := by
        refine (Category.id_comp _).trans (funext fun i ↦ ?_)
        exact congrArg some (Subsingleton.elim (α := Fin 1) _ _) },
    fun _ _ _ ↦ Fin.le_last _⟩

include halg hF hFG hA in
/-- **Over a trivial algebra the bar construction ends at the tensor product.** -/
theorem isCoCartesianEdge_pairToTop
    (hcol : NerveCone.IsColimitOver q (nerveMap labelBarCone ≫ F)) :
    IsCoCartesianEdge q (F.app (op ⦋1⦌) (ComposableArrows.mk₁ pairToTop)) := by
  have hp : IsCoCartesianFibration q := hq.isCoCartesianFibration
  let o : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ ↦ ⦋0⦌)
  have ho : IsInitial o := initialOpOfTerminal (IsTerminal.ofUniqueHom
    (fun X k ↦ SimplexCategory.isTerminalZero.from (X.shape k)) fun _ _ ↦ DeltaN.hom_zero_ext _ _)
  have h := NerveCone.isCoCartesianEdge_edge_of_isInitial (p := (q : C ⟶ nerve FinPtd.{u})) hp ho
    labelBarCone F hcol fun k ↦ isCoCartesianEdge_pairLabel f halg hF hFG hA (pairBar.map (ho.to k))
  let g : pairLabel.obj (start pairChain.{u}) ⟶ pairLabel.obj (pairBar.obj o) :=
    pairLabel.map ((isInitialStart pairChain).to _)
  let g' : pairLabel.obj (pairBar.obj o) ⟶ top := labelBarCone.map (Join.edge o (0 : Fin 1))
  have hg : g ≫ g' = pairToTop := by
    refine LabelledSemiInert.hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext
      (Subsingleton.elim _ _) (funext fun i : Fin 2 ↦ ?_)))
    have h₁ : g.toHom.hom.right i = (DeltaN.cutArrow.obj (op (DeltaN.bar.obj o.unop))).obj.hom i :=
      rfl
    have h₂ : ∀ p, g'.toHom.hom.right p = some (0 : Fin 1) := fun p ↦ rfl
    change (g.toHom.hom.right i).bind g'.toHom.hom.right = some (0 : Fin 1)
    rw [h₁, DeltaN.cutArrow_bar_hom o.unop i]
    exact h₂ _
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff g g' pairToTop).2 hg
  have := IsCoCartesianEdge.long_of_triangle hp.1 (t.map F).simplex
    ((t.map F).d₂.symm ▸ isCoCartesianEdge_pairLabel f halg hF hFG hA _) ((t.map F).d₀.symm ▸ h)
  rwa [(t.map F).d₁] at this

end

/-- The pair to the values of the module at the end. -/
def pairToSecond : pairLabel.obj (start pairChain.{u}) ⟶
    (ofSemiInert _).obj ((atPosition 1).obj secondArrow) :=
  ⟨ObjectProperty.homMk
    { left := homOfLE (Fin.zero_le _)
      right := 𝟙 (FinPtd.of.{u} 2)
      w := rfl }, fun _ _ _ ↦ Fin.le_last _⟩

/-- A point that `ρ^j` keeps is the `j`th one. -/
theorem eq_of_rho {n : ℕ} {j z : Fin n} {z' : Fin 1} (h : FinPtd.rho.{u} n j z = some z') :
    z = j := by
  by_contra hz
  exact nomatch (if_neg hz).symm.trans h

/-- The second member of a pair has the label `0`. -/
theorem label_pair {z : Fin 2} {z' : Fin 1} (h : FinPtd.rho.{u} 2 1 z = some z') :
    (pairLabel.obj (start pairChain.{u})).label z = 0 := by
  obtain rfl := eq_of_rho.{u} h
  exact markLabel_of_ne (X := FinPtd.of.{u} 2) (x := some (0 : Fin 2))
    fun h ↦ absurd (Option.some.inj h) (show (0 : Fin 2) ≠ 1 by decide)

/-- The pair to its second member. -/
def pairToModule : pairLabel.obj (start pairChain.{u}) ⟶
    (ofSemiInert _).obj ((atPosition 0).obj oneArrow) :=
  ⟨ObjectProperty.homMk
    { left := 𝟙 _
      right := FinPtd.rho.{u} 2 1
      w := by
        refine (Category.id_comp _).trans (funext fun i : Fin 1 ↦ ?_)
        exact congrArg some (Subsingleton.elim i 0) }, fun _ _ h ↦ (label_pair h).le⟩

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {A B : (operadAlgebras (𝟙 NFin.{u}) C.proj : SSet.{u}) _⦋0⦌} (f : SSet.Edge A B)
  (hA : ∀ g, IsCoCartesianEdge C.proj ((algebraSection C.proj A).app (op ⦋1⦌) g))
  {M N : (allModules C : SSet.{u}) _⦋0⦌} (ε : SSet.Edge M N)
  (hε : CommutativeModuleSimplex.chain ε.edge.1 = SSet.yonedaEquiv.symm (pointChain.{u} 1))
  (halg : CommutativeModuleSimplex.algebra ε.edge.1 = SSet.yonedaEquiv.symm f.edge)

include hA hε halg in
/-- **Transports from a trivial algebra are free.** -/
theorem hasFreeAction_of_isTransport (h : HasTransports C.proj)
    (ht : LabelledSemiInert.IsTransport C.proj (edgeFamily C.proj ε.edge.1)) :
    HasFreeAction (homotopyIndex C.proj) (moduleMap algebraArrow N) (moduleMap moduleArrow N)
      (moduleMap actionArrow N) (moduleComponent oneArrow ε) := by
  have hq := C.isSymmetricMonoidal
  obtain ⟨F, hF, hFG⟩ := h.exists_admissible (pointChain.{u} 1) _
    (CommutativeModuleSimplex.isInertPreserving_toNerve ε.edge.1 hε)
  have hcol := (isTransport_toNerve_iff ε.edge.1 hε).2 ht F hF hFG top not_isInitialPart_top
  have hcol' : NerveCone.IsColimitOver C.proj (nerveMap labelBarCone ≫ F) :=
    hcol.mapPair hq.isCoCartesianFibration
      (fun Z _ k z hk ↦ isColimitCylinder_whiskerRight_of_isCofinal
        isCofinal_nerveMap_labelBar hk)
      (γ := KanExtension.cone IsInitialPart (ComposableArrows.mk₀ LabelledSemiInert.top) ⋙
        LabelledSemiInert.forget _ ⋙ ObjectProperty.ι _ ⋙
          Comma.snd (pointChain.{u} 1) (𝟭 FinPtd.{u}))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hF.1).trans rfl))
  have hfold := isCoCartesianEdge_pairToTop f halg hF hFG hA hcol'
  let P₀ : LabelledSemiInert (pointChain.{u} 1) := pairLabel.obj (start pairChain.{u})
  let T : SemiInertFrom.{u} 1 → LabelledSemiInert (pointChain.{u} 1) :=
    fun b ↦ (ofSemiInert _).obj ((atPosition 1).obj b)
  let t : ∀ {b b' : SemiInertFrom.{u} 1}, (b ⟶ b') → (T b ⟶ T b') :=
    fun g ↦ (ofSemiInert _).map ((atPosition 1).map g)
  have hmap : ∀ {a b : SemiInertOver (pointChain.{u} 1)} (g : a ⟶ b),
      (CommutativeModuleSimplex.toNerve ε.edge.1 hε).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
        F.app (op ⦋1⦌) (ComposableArrows.mk₁ ((ofSemiInert _).map g)) := fun g ↦ by
    rw [← hFG]
    exact congrArg (F.app (op ⦋1⦌)) (nerveMap_app_mk₁ (ofSemiInert _) g)
  have hT : ∀ {b b' : SemiInertFrom.{u} 1} (g : b ⟶ b'),
      ((LocalizationExistence.pairEdge (nerve.edgeMk g) (Edge.id N)).map (moduleValues C)).edge =
        ((nerve.edgeMk (t g)).map F).edge := fun g ↦ (moduleMap_edge_eq ε hε g).trans (hmap _)
  have hv : ∀ {J : Type u} [Category.{0} J] (G : J ⥤ LabelledSemiInert (pointChain.{u} 1)) (j : J),
      (nerveMap G ≫ F).app (op ⦋0⦌) (nerveEquiv.symm j) =
        F.app (op ⦋0⦌) (nerveEquiv.symm (G.obj j)) := fun G j ↦
    congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hTv : ∀ b : SemiInertFrom.{u} 1, F.app (op ⦋0⦌) (nerveEquiv.symm (T b)) =
      (moduleValues C).app (op ⦋0⦌) (nerveEquiv.symm b, N) := fun b ↦ by
    rw [moduleValues_end ε hε b, ← hFG]
    exact (hv _ _).symm
  have hTs : F.app (op ⦋0⦌) (nerveEquiv.symm ((ofSemiInert _).obj ((atPosition 0).obj oneArrow))) =
      (moduleValues C).app (op ⦋0⦌) (nerveEquiv.symm oneArrow, M) := by
    rw [moduleValues_start ε hε, ← hFG]
    exact (hv _ _).symm
  -- the values of the extension at arrows to the module at the end
  let ev : ∀ {b : SemiInertFrom.{u} 1}, (P₀ ⟶ T b) → SSet.Edge
      (F.app (op ⦋0⦌) (nerveEquiv.symm P₀))
      ((moduleValues C).app (op ⦋0⦌) (nerveEquiv.symm b, N)) :=
    fun {b} k ↦ Edge.mk (F.app (op ⦋1⦌) (ComposableArrows.mk₁ k)) ((nerve.edgeMk k).map F).src_eq
      (((nerve.edgeMk k).map F).tgt_eq.trans (hTv b))
  have hev : ∀ {b b' : SemiInertFrom.{u} 1} (k : P₀ ⟶ T b) (g : b ⟶ b'),
      HomotopyCategory.homMk (ev k).toTruncated ≫ moduleMap g N =
        HomotopyCategory.homMk (ev (k ≫ t g)).toTruncated :=
    fun k g ↦ homMk_comp_homMk_of_nerve F k (t g) rfl (hT g) rfl
  let a : SSet.Edge (F.app (op ⦋0⦌) (nerveEquiv.symm P₀))
      ((moduleValues C).app (op ⦋0⦌) (nerveEquiv.symm oneArrow, M)) :=
    Edge.mk (F.app (op ⦋1⦌) (ComposableArrows.mk₁ pairToModule))
      ((nerve.edgeMk pairToModule).map F).src_eq
      (((nerve.edgeMk pairToModule).map F).tgt_eq.trans hTs)
  have hlift : ∀ {b : LabelledSemiInert (pointChain.{u} 1)} (k : P₀ ⟶ b),
      (projNerve C).app (op ⦋1⦌) (F.app (op ⦋1⦌) (ComposableArrows.mk₁ k)) =
        ComposableArrows.mk₁ k.toHom.hom.right := fun k ↦ by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 (op ⦋1⦌))
      (ComposableArrows.mk₁ k)).trans ?_
    exact ComposableArrows.ext₁ (G := ComposableArrows.mk₁ k.toHom.hom.right) rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h₀ : IsInertHom (pairToSecond ≫ t algebraArrow) := by
    refine ⟨isInert_rho 0, fun z z' h ↦ ?_, Or.inr fun _ ↦ rfl⟩
    obtain rfl := eq_of_rho.{u} h
    exact markLabel_self (X := FinPtd.of.{u} 2) (x := some (0 : Fin 2)) (l := 0) rfl
  have h₁ : IsInertHom pairToModule := ⟨isInert_rho 1, fun _ _ h ↦ label_pair h, Or.inl rfl⟩
  refine ⟨_, HomotopyCategory.homMk (ev pairToSecond).toTruncated,
    HomotopyCategory.homMk a.toTruncated, ?_, ?_, ?_, ?_⟩
  · refine (congrArg ((homotopyIndex C.proj).IsStronglyCocartesian (FinPtd.rho.{u} 2 0))
      (hev pairToSecond algebraArrow)).mpr ?_
    exact IsCoCartesianEdge.isStronglyCocartesian_homMk (p := projNerve C)
      (e := ev (pairToSecond ≫ t algebraArrow)) (hF.2 _ _ _ h₀) _ (hlift _)
  · exact IsCoCartesianEdge.isStronglyCocartesian_homMk (p := projNerve C) (e := a)
      (hF.2 _ _ _ h₁) _ (hlift _)
  · refine (hev pairToSecond moduleArrow).trans (homMk_comp_homMk_of_nerve F pairToModule
      ((ofSemiInert _).map positionStep) (e := a) (e'' := ev (pairToSecond ≫ t moduleArrow)) rfl
      ((moduleComponent_edge_eq ε hε).trans (hmap _))
      (congrArg (F.app (op ⦋1⦌)) (congrArg ComposableArrows.mk₁ ?_))).symm
    exact LabelledSemiInert.hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext
      (Subsingleton.elim _ _) ((Category.id_comp _).trans (Category.comp_id _).symm)))
  · refine (congrArg (Operators.IsUniversalArrow (homotopyIndex C.proj))
      (hev pairToSecond actionArrow)).mpr (isUniversalArrow_edgeClass C ?_)
    refine (congrArg (IsCoCartesianEdge C.proj) (congrArg (F.app (op ⦋1⦌))
      (congrArg ComposableArrows.mk₁ ?_))).mpr hfold
    exact LabelledSemiInert.hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext
      (Subsingleton.elim _ _) rfl))

end commutativeModulesOver

end InfinityCat
