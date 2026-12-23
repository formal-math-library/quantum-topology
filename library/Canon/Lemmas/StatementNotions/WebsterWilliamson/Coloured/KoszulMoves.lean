import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.KoszulClasses

/-!
# The maps of the letters and the classes of Koszul cycles

Two edges of open webs are identified. The classes of the Koszul cycles are compatible with the maps
of negative and of positive letters.

## Main definitions

* `WebsterWilliamson.QuotientStack.FlagTheory.KoszulClasses.RespectsImages`: the classes are
  compatible with the direct images for pivots.

## Main results

* `WebsterWilliamson.Web.Move.Hom.IsClosing.lower_mem`: the map of a negative letter.
* `WebsterWilliamson.Web.Move.Hom.IsClosing.raise_mem`: the map of a positive letter.
-/

open CategoryTheory Soergel

noncomputable section

universe w

namespace WebsterWilliamson

open QuotientStack

variable {N : ℕ} {k R : Type} [Field k] [CommRing R] {T₀ T : FlagTheory.{w} k R} {G₀ : T₀.Grading}
  {G : T.Grading} {l : ℤ} (K : T₀.KoszulClasses G₀ G N l)

namespace Web.Hom.IsClosing

variable {V W : Web N} {f : V.Hom W} {x₀ x₁ : W.Edge} (h : f.IsClosing x₀ x₁)

/-- The Koszul cycles for the classes of the strands of two edges. -/
def cycles (T₀ : FlagTheory.{w} k R) (l : ℤ) : Submodule R (Finset (Fin N) → T₀.H (W.stack k)) :=
  koszulKernel (fun s ↦ T₀.mul (h.left k s) - T₀.mul (h.right k s)) l

/-- The classes of the Koszul cycles on the web in which two edges are identified. -/
def classes : Submodule R ((Finset (Fin N) → T₀.H (W.stack k)) × T.H (V.stack k)) :=
  K.classes (f.map k) (h.left k) (h.right k)

/-- Maps that commute with the products with the classes of the strands take cycles to cycles. -/
theorem compLeft_mem_cycles {V' W' : Web N} {f' : V'.Hom W'} {y₀ y₁ : W'.Edge}
    (h' : f'.IsClosing y₀ y₁) {g : T₀.H (W.stack k) →ₗ[R] T₀.H (W'.stack k)}
    (hl : ∀ s z, g (T₀.mul (h.left k s) z) = T₀.mul (h'.left k s) (g z))
    (hr : ∀ s z, g (T₀.mul (h.right k s) z) = T₀.mul (h'.right k s) (g z))
    {x : Finset (Fin N) → T₀.H (W.stack k)} (hx : x ∈ h.cycles T₀ l) :
    g.compLeft _ x ∈ h'.cycles T₀ l :=
  compLeft_mem_koszulKernel (fun s z ↦ by
    rw [LinearMap.sub_apply, map_sub, hl, hr, LinearMap.sub_apply]) hx

include h in
theorem strandSize_eq (y : W.Edge) (q : Fin N) : V.strandSize (f.edge y) q = W.strandSize y q :=
  congrArg Finset.card (Finset.filter_congr fun i _ ↦ ⟨f.edge_eq y i q, h.edge_eq y i q⟩)

variable [Finite V.Vertex] [Finite V.Edge] [Finite W.Vertex] [Finite W.Edge]

/-- The direct images for an index that is split off respect the classes of the Koszul cycles. -/
theorem splitImage_mem (hW : W.IsOpen) {y : W.Edge} (hy : y ≠ x₀ ∧ y ≠ x₁) {e : V.Edge}
    (he : f.edge y = e) {q q' : Fin N} (hq : q = q') {g : (V.splitOff e q').Hom (W.splitOff y q)}
    (hv : g.vertex = f.vertex) (he' : g.edge = f.edge) {x : Finset (Fin N) → T₀.H _} {z : T.H _}
    (hx : x ∈ (h.splitOff hy he hq hv he').cycles T₀ l)
    (hxz : (x, z) ∈ (h.splitOff hy he hq hv he').classes K) :
    ((T₀.splitImage W y q).compLeft _ x, T.splitImage V e q' z) ∈ h.classes K := by
  subst he hq
  cases g
  cases hv
  cases he'
  have hn := h.strandSize_eq y q
  have b := T.bijective_powerSum_fromSplitOff V (f.edge y) q
  have b' : Function.Bijective (T.powerSum (V.isSplit_fromSplitOff (f.edge y) q).isSmooth
      (V.isSplit_fromSplitOff (f.edge y) q).character (W.strandSize y q)) := hn ▸ b
  have hb : T.splitImage V (f.edge y) q z = FlagTheory.coefficient b'
      ⟨_, Nat.sub_lt (W.strandSize_pos y q) one_pos⟩ z := by
    rw [FlagTheory.splitImage, FlagTheory.coefficient_of_eq b hn b']
    exact congrArg (FlagTheory.coefficient b' · z) (Fin.ext (congrArg (· - 1) hn))
  have hW' : (W.splitOff y q).IsOpen := ⟨hW.injective_right, hW.exists_lt⟩
  rw [hb]
  exact K.coefficient_mem ((h.splitOff hy rfl rfl rfl rfl).map k) (hW'.isOverOpenWeb k) (h.map k)
    (hW.isOverOpenWeb k) rfl (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      (T₀.bijective_powerSum_fromSplitOff W y q) b' _ hx hxz

/-- The constant coefficient for the strands of an edge respects the classes of Koszul cycles. -/
theorem constantTerm_mem (hW : W.IsOpen) {y : W.Edge} (hy : y ≠ x₀ ∧ y ≠ x₁) {e : V.Edge}
    (he : f.edge y = e) {g : (V.flagsAt {e}).Hom (W.flagsAt {y})}
    (hv : g.vertex = f.vertex) (he' : g.edge = f.edge) {x : Finset (Fin N) → T₀.H _} {z : T.H _}
    (hx : x ∈ (h.flagsAt hy he hv he').cycles T₀ l)
    (hxz : (x, z) ∈ (h.flagsAt hy he hv he').classes K) :
    ((T₀.constantTerm W y).compLeft _ x, T.constantTerm V e z) ∈ h.classes K := by
  have h₂ := h.flagsAt hy he hv he'
  subst he
  cases g
  cases hv
  cases he'
  have hE : blockExponents (W.edge y) = blockExponents (V.edge (f.edge y)) :=
    blockExponents_congr fun i j ↦ ⟨h.edge_eq y i j, f.edge_eq y i j⟩
  have h₀ : 0 ∈ blockExponents (W.edge y) := by simp [mem_blockExponents]
  have hW' : (W.flagsAt {y}).IsOpen := ⟨hW.injective_right, hW.exists_lt⟩
  have h₁ := h₂.map k
  let E := LinearEquiv.ofBijective _ (T₀.bijective_edgeMap (W := W) (x₀ := y) rfl)
  have hsum (x : blockExponents (W.edge y) → Finset (Fin N) → T₀.H (W.stack k))
      (v : blockExponents (W.edge y) → T.H (V.stack k)) (hxv : ∀ e, (x e, v e) ∈ h.classes K) :
      (fun B ↦ T₀.edgeMap W y _ fun e ↦ x e B, T.edgeMap V (f.edge y) _ v) ∈
        h₂.classes K := by
    have := (h₂.classes K).sum_mem fun e (_ : e ∈ Finset.univ) ↦
      K.eval_mem h₁ (hW'.isOverOpenWeb k) (η := W.edgeCharacter k y)
        (η' := V.edgeCharacter k (f.edge y)) (fun _ _ _ _ _ ↦ rfl) (monomialOf e.1) <|
          K.pull_mem h₁ (hW'.isOverOpenWeb k) (h.map k) (hW.isOverOpenWeb k)
            (W.isSmooth_fromFlagsAt _ k) (V.isSmooth_fromFlagsAt _ k) rfl (fun _ _ _ _ _ ↦ rfl)
              (fun _ _ _ _ _ ↦ rfl) (hxv e)
    convert this using 1
    refine Prod.ext (funext fun B ↦ ?_) ?_
    · rw [Prod.fst_sum, Finset.sum_apply]
      exact T₀.edgeMap_apply ..
    · rw [Prod.snd_sum, T.edgeMap_apply]
  have hmul {χ : Character ((W.flagsAt {y}).stack k)} {χ' : Character (W.stack k)}
      (hχ : ∀ (A : Type) [CommRing A] [Algebra k A] (g : ((W.flagsAt {y}).stack k).Group A),
        χ'.value A (((W.fromFlagsAt {y}).map k).onGroup A g) = χ.value A g) (e z) :
      E.symm (T₀.mul χ z) e = T₀.mul χ' (E.symm z e) := by
    obtain ⟨z, rfl⟩ := E.surjective z
    have : E.symm (T₀.mul χ (E z)) = fun e ↦ T₀.mul χ' (z e) := E.symm_apply_eq.2 <|
      T₀.map_edgeMap (fun z ↦ (T₀.pull_mul _ hχ z).symm)
        (fun i z ↦ LinearMap.congr_fun (T₀.commute _ _).eq z) _ z
    rw [E.symm_apply_apply, this]
  have hex (e : blockExponents (W.edge y)) :
      ∃ v, ((LinearMap.proj e ∘ₗ E.symm.toLinearMap).compLeft _ x, v) ∈ h.classes K :=
    K.exists_class (h.map k) (hW.isOverOpenWeb k) <| compLeft_mem_koszulKernel (fun s z ↦ by
      rw [LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
      exact congrArg₂ _ (hmul (fun _ _ _ _ ↦ rfl) e z) (hmul (fun _ _ _ _ ↦ rfl) e z)) hx
  obtain ⟨v, rfl, hv⟩ := (K.isKoszulHomology h₁ (hW'.isOverOpenWeb k)).exists_coefficients
    E.apply_symm_apply hsum hex hxz
  rw [T.constantTerm_edgeMap hE h₀]
  exact hv ⟨0, h₀⟩

end Web.Hom.IsClosing

/-- The direct images for pivots respect the classes of the Koszul cycles. -/
structure QuotientStack.FlagTheory.KoszulClasses.RespectsImages (I₀ : T₀.PivotImage)
    (I : T.PivotImage) : Prop where
  push_mem {V W : Web N} [Finite W.Vertex] [Finite W.Edge] {f : V.Hom W} {x₀ x₁ : W.Edge}
    (h : f.IsClosing x₀ x₁) (hW : W.IsOpen) (p : W.Pivot)
    (hp : Function.Injective (W.edge (W.left p.vertex)))
    {x : Finset (Fin N) → T₀.H (p.web.stack k)} {y : T.H ((p.pullback f).web.stack k)}
    (hx : x ∈ (h.webMap p).cycles T₀ l) (hxy : (x, y) ∈ (h.webMap p).classes K) :
    ((I₀.push p hp).compLeft _ x, I.push (p.pullback f) (p.injective_edge_pullback hp f) y) ∈
      h.classes K

namespace Web.Move.Hom.IsClosing

variable {V V' W W' : Web N} {m : V.Move V'} {m' : W.Move W'} {f : m.Hom m'} {x₀ x₁ : W'.Edge}
  (h : f.IsClosing x₀ x₁) [Finite W.Vertex] [Finite W.Edge] [Finite W'.Vertex] [Finite W'.Edge]

/-- The map of a negative letter respects the classes of the Koszul cycles. -/
theorem lower_mem [Finite V'.Vertex] [Finite V'.Edge] {x : Finset (Fin N) → T₀.H (W.stack k)}
    {y : T.H (V.stack k)} (hx : x ∈ h.source.cycles T₀ l) (hxy : (x, y) ∈ h.source.classes K) :
    ((m'.lower T₀).compLeft _ x, m.lower T y) ∈ h.target.classes K := by
  have b := m.bijective_powerSum T
  have b' : Function.Bijective (T.powerSum (m.isSmooth_toTarget k) (m.character k) m'.rank) :=
    f.rank_eq ▸ b
  have hb (y) : FlagTheory.coefficient b ⟨m.rank - 1, Nat.sub_lt m.rank_pos one_pos⟩ y =
      FlagTheory.coefficient b' ⟨m'.rank - 1, Nat.sub_lt m'.rank_pos one_pos⟩ y := by
    rw [FlagTheory.coefficient_of_eq b f.rank_eq b']
    exact congrArg (FlagTheory.coefficient b' · y) (Fin.ext (congrArg (· - 1) f.rank_eq))
  have hW : m'.web.IsOpen := ⟨h.isOpen_source.injective_right, h.isOpen_source.exists_lt⟩
  have hS := m'.pivot.isOverOpenWeb_cell hW k
  rw [lower_apply, hb]
  refine K.coefficient_mem (h.cell k) hS (h.target.map k) (h.isOpen_target.isOverOpenWeb k)
    (f.toTarget_comp_cell k).symm (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
      (f.character_cell k) (m'.bijective_powerSum T₀) b' _
        (compLeft_mem_koszulKernel (fun s z ↦ ?_) hx)
      (K.pull_mem (h.cell k) hS (h.source.map k) (h.isOpen_source.isOverOpenWeb k)
        (m'.isSmooth_toSource k) (m.isSmooth_toSource k) (f.toSource_comp_cell k).symm
          (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) hxy)
  rw [LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
  exact congrArg₂ _ (T₀.pull_mul _ (fun _ _ _ _ ↦ rfl) z) (T₀.pull_mul _ (fun _ _ _ _ ↦ rfl) z)

/-- The map of a positive letter respects the classes of the Koszul cycles. -/
theorem raise_mem [Finite V.Vertex] [Finite V.Edge] {I₀ : T₀.PivotImage} {I : T.PivotImage}
    (hK : K.RespectsImages I₀ I) {x : Finset (Fin N) → T₀.H (W'.stack k)} {y : T.H (V'.stack k)}
    (hx : x ∈ h.target.cycles T₀ l) (hxy : (x, y) ∈ h.target.classes K) :
    ((m'.raise I₀).compLeft _ x, m.raise I y) ∈ h.source.classes K := by
  have hW : m'.leftWeb.IsOpen := ⟨h.isOpen_source.injective_right, h.isOpen_source.exists_lt⟩
  have hW₁ : m'.web.IsOpen := ⟨h.isOpen_source.injective_right, h.isOpen_source.exists_lt⟩
  have hW₂ : m'.flagWeb.IsOpen := ⟨h.isOpen_source.injective_right, h.isOpen_source.exists_lt⟩
  have hW₃ : m'.flagPivot.web.IsOpen :=
    ⟨h.isOpen_source.injective_right, h.isOpen_source.exists_lt⟩
  have hp : m'.flagPivot.pullback f.flagWeb = m.flagPivot := Pivot.ext f.vertex_center f.index_eq
  obtain ⟨g, hg, hv, he⟩ : ∃ g : (m'.flagPivot.pullback f.flagWeb).web.Hom V',
      (g.map k).IsSmooth ∧ g.vertex = m.flagTarget.vertex ∧ g.edge = m.flagTarget.edge := by
    rw [hp]
    exact ⟨m.flagTarget, m.isSmooth_flagTarget, rfl, rfl⟩
  have hy := I.push_pull_of_eq hp.symm m.injective_edge_flagPivot
    (m'.flagPivot.injective_edge_pullback m'.injective_edge_flagPivot f.flagWeb) hv.symm he.symm
    m.isSmooth_flagTarget hg y
  have h₀ := h.flagWeb.webMap m'.flagPivot
  have hc : m'.flagTarget.comp (m'.flagPivot.webMap h.flagWeb.bijective_vertex.1) =
      f.target.comp g := by
    refine Hom.ext (funext fun a ↦ ?_) (funext fun x ↦ ?_)
    · exact (f.vertex_apply a).trans (congrFun hv _).symm
    · exact (f.edge_apply x).trans (congrFun he _).symm
  have : Finite m'.flagPivot.web.Vertex := inferInstanceAs (Finite W.Vertex)
  have : Finite m'.flagPivot.web.Edge := inferInstanceAs (Finite W.Edge)
  have h₁ := K.pull_mem (h₀.map k) (hW₃.isOverOpenWeb k) (h.target.map k)
    (h.isOpen_target.isOverOpenWeb k) m'.isSmooth_flagTarget hg (congrArg (Hom.map k) hc.symm)
      (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) hxy
  have hx₁ := h.target.compLeft_mem_cycles h₀ (g := T₀.pull m'.isSmooth_flagTarget)
    (fun _ ↦ T₀.pull_mul _ fun _ _ _ _ ↦ rfl) (fun _ ↦ T₀.pull_mul _ fun _ _ _ _ ↦ rfl) hx
  have h₂ := hK.push_mem h.flagWeb hW₂ m'.flagPivot m'.injective_edge_flagPivot hx₁ h₁
  have hx₂ := h₀.compLeft_mem_cycles h.flagWeb
    (g := I₀.push m'.flagPivot m'.injective_edge_flagPivot)
      (fun _ ↦ I₀.push_mul _ _ fun _ _ _ _ ↦ rfl) (fun _ ↦ I₀.push_mul _ _ fun _ _ _ _ ↦ rfl) hx₁
  have h₃ := h.web.constantTerm_mem K hW₁ h.leftEdge_ne f.source_leftEdge (g := f.flagWeb) rfl rfl
    hx₂ h₂
  have hx₃ := h.flagWeb.compLeft_mem_cycles h.web (g := T₀.constantTerm m'.web m'.leftEdge)
    (fun _ ↦ T₀.constantTerm_mul fun _ _ _ _ ↦ rfl)
      (fun _ ↦ T₀.constantTerm_mul fun _ _ _ _ ↦ rfl) hx₂
  have h₄ := h.leftWeb.splitImage_mem K hW h.rightEdge_ne f.source_rightEdge f.index_eq
    (g := f.web) rfl rfl hx₃ h₃
  have hx₄ := h.web.compLeft_mem_cycles h.leftWeb
    (g := T₀.splitImage m'.leftWeb m'.rightEdge m'.index)
      (fun _ ↦ T₀.splitImage_mul fun _ _ _ _ ↦ rfl)
        (fun _ ↦ T₀.splitImage_mul fun _ _ _ _ ↦ rfl) hx₃
  have h₅ := h.source.splitImage_mem K h.isOpen_source h.leftEdge_ne f.source_leftEdge f.index_eq
    (g := f.leftWeb) rfl rfl hx₄ h₄
  rwa [← hy] at h₅

end Web.Move.Hom.IsClosing

end WebsterWilliamson
