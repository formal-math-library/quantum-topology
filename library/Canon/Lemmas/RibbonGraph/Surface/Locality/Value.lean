/-
The value of a system on a list of cuts of a diagram, for the locality of skein categories in
Cooke, Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.Chain
import Canon.Lemmas.RibbonGraph.Surface.Locality.Pieces

/-!
# Values of lists of cuts

A list of cuts of a diagram between two heights gives the successive levels and, for each slab,
a member of the family over which it lies. The value of a system on the chain of the slabs does
not depend on the framings chosen at the levels, is multiplicative, and does not change when the
list is refined inside the members.

## Main definitions

* `RibbonGraphB.SkeinSystem.link`: the comparison between reframed boundaries.
* `RibbonGraphB.SurfaceDiagram.IsCutList`, `RibbonGraphB.SurfaceChain.IsSlicing`.
* `RibbonGraphB.SkeinSystem.cutValue`: the value of a list of cuts.

## Main statements

* `RibbonGraphB.SkeinSystem.chainValue_eq_cutValue`
* `RibbonGraphB.SkeinSystem.cutValue_append`
* `RibbonGraphB.SkeinSystem.cutValue_refines`
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u v' u'

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {P : Opens M → Prop}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- A list of pairs of a member and a height is a list of slabs of the diagram from `a` to `b`
with the property `Q` at their ends: the heights increase to `b`, they and `a` have the property,
and between successive ones the diagram lies over the member. -/
def SurfaceDiagram.IsSlabList (S : SurfaceDiagram U A B) (P : Opens M → Prop) (Q : ℝ → Prop) :
    ℝ → List (Opens M × ℝ) → ℝ → Prop
  | a, [], b => a = b
  | a, (W, c) :: l, b => P W ∧ 0 ≤ a ∧ a < c ∧ c ≤ 1 ∧ Q a ∧ Q c ∧
      (∀ x ∈ S.support, x.2 ∈ Icc a c → x.1 ∈ W) ∧ S.IsSlabList P Q c l b

/-- A list of cuts is a list of slabs whose ends are cuts. -/
abbrev SurfaceDiagram.IsCutList (S : SurfaceDiagram U A B) (P : Opens M → Prop) :
    ℝ → List (Opens M × ℝ) → ℝ → Prop :=
  S.IsSlabList P S.IsCut

/-- A chain is a slicing of the diagram from `a` along the list when its diagrams have the
figures of the slabs. -/
def SurfaceChain.IsSlicing (S : SurfaceDiagram U A B) :
    ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}, ℝ → List (Opens M × ℝ) → SurfaceChain P X Y → Prop
  | _, _, _, [], .nil _ => True
  | _, _, a, (W, c) :: l, .cons W' _ _ _ T L =>
    W' = W ∧ T.figure = S.figure.slabPart a c ∧ SurfaceChain.IsSlicing S c l L
  | _, _, _, _, _ => False

/-- A list of slabs refines another one when it splits at the heights of the other into lists
with smaller members. -/
def SlabRefines : List (Opens M × ℝ) → List (Opens M × ℝ) → Prop
  | [], l' => l' = []
  | (W, c) :: l, l' => ∃ l₁ W' l₂, l' = l₁ ++ (W', c) :: l₂ ∧
      (∀ p ∈ l₁ ++ [(W', c)], p.1 ≤ W) ∧ SlabRefines l l₂

namespace SurfaceDiagram

variable {S : SurfaceDiagram U A B} {Q : ℝ → Prop} {a b c : ℝ}

/-- The heights of a list of slabs increase. -/
theorem IsSlabList.le : ∀ {a b : ℝ} {l : List (Opens M × ℝ)}, S.IsSlabList P Q a l b → a ≤ b
  | _, _, [], h => le_of_eq h
  | _, _, _ :: _, ⟨_, _, hac, _, _, _, _, h⟩ => hac.le.trans (IsSlabList.le h)

/-- A non-empty list of slabs goes strictly up. -/
theorem IsSlabList.lt {W : Opens M} {l : List (Opens M × ℝ)}
    (h : S.IsSlabList P Q a ((W, c) :: l) b) : a < b :=
  h.2.2.1.trans_le h.2.2.2.2.2.2.2.le

/-- Two lists of slabs, one after the other, form a list of slabs. -/
theorem IsSlabList.append : ∀ {a : ℝ} {l l' : List (Opens M × ℝ)}, S.IsSlabList P Q a l b →
    S.IsSlabList P Q b l' c → S.IsSlabList P Q a (l ++ l') c
  | _, [], _, h, h' => by
    obtain rfl : _ = b := h
    exact h'
  | _, _ :: _, _, ⟨h1, h2, h3, h4, h5, h6, h7, h⟩, h' =>
    ⟨h1, h2, h3, h4, h5, h6, h7, IsSlabList.append h h'⟩

/-- A list of slabs splits at each of its heights. -/
theorem IsSlabList.split : ∀ {l₁ : List (Opens M × ℝ)} {a : ℝ} {W : Opens M}
    {l₂ : List (Opens M × ℝ)}, S.IsSlabList P Q a (l₁ ++ (W, c) :: l₂) b →
    S.IsSlabList P Q a (l₁ ++ [(W, c)]) c ∧ S.IsSlabList P Q c l₂ b
  | [], _, _, _, ⟨h1, h2, h3, h4, h5, h6, h7, h⟩ => ⟨⟨h1, h2, h3, h4, h5, h6, h7, rfl⟩, h⟩
  | _ :: _, _, _, _, ⟨h1, h2, h3, h4, h5, h6, h7, h⟩ =>
    ⟨⟨h1, h2, h3, h4, h5, h6, h7, (IsSlabList.split h).1⟩, (IsSlabList.split h).2⟩

/-- The last height of a list of slabs inherits the property at the ends. -/
theorem IsSlabList.end_mem : ∀ {a : ℝ} {l : List (Opens M × ℝ)}, S.IsSlabList P Q a l b →
    Q a → a ∈ Icc (0 : ℝ) 1 → Q b ∧ b ∈ Icc (0 : ℝ) 1
  | _, [], h, ha, ha' => by
    obtain rfl : _ = b := h
    exact ⟨ha, ha'⟩
  | _, _ :: _, ⟨_, h2, h3, h4, _, h6, _, h⟩, _, _ =>
    IsSlabList.end_mem h h6 ⟨h2.trans h3.le, h4⟩

end SurfaceDiagram

variable [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} [T2Space M]
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]

namespace SkeinSystem

variable (Ψ : SkeinSystem k θ E P) (hP : IsFineBasisOn U P)
  {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {W : Opens M} (hW : P W)

/-- Diagrams over a member with one figure have one value. -/
theorem chainValue_single_congr {hX : ∀ a ∈ X.pts, a.1.proj ∈ W}
    {hY : ∀ a ∈ Y.pts, a.1.proj ∈ W}
    (T T' : SurfaceDiagram W (X.restrict W hX) (Y.restrict W hY))
    (h : T'.figure = T.figure) :
    Ψ.chainValue hP (.cons W hW hX hY T (.nil Y)) =
      Ψ.chainValue hP (.cons W hW hX hY T' (.nil Y)) := by
  rw [Ψ.chainValue_single hP, Ψ.chainValue_single hP,
    show SkeinCat.homMk k θ T = SkeinCat.homMk k θ T' from
      congrArg (SkeinCat.proj k θ W).map (SurfaceRibbonCat.toHom_eq_of_figure_eq k h)]

omit [T2Space M] in
/-- The values of two diagrams over one member compose to the value of their composite. -/
theorem chainValue_single_comp {hX : ∀ a ∈ X.pts, a.1.proj ∈ W}
    {hY : ∀ a ∈ Y.pts, a.1.proj ∈ W} {hZ : ∀ a ∈ Z.pts, a.1.proj ∈ W}
    (T₀ : SurfaceDiagram W (X.restrict W hX) (Y.restrict W hY))
    (T₁ : SurfaceDiagram W (Y.restrict W hY) (Z.restrict W hZ)) :
    Ψ.chainValue hP (.cons W hW hX hY T₀ (.nil Y)) ≫
        Ψ.chainValue hP (.cons W hW hY hZ T₁ (.nil Z)) =
      (Ψ.baseIso hP X hW hX).hom ≫ (Ψ.app W hW).map
        ((SkeinCat.proj k θ W).map (T₀.toHom k ≫ T₁.toHom k)) ≫ (Ψ.baseIso hP Z hW hZ).inv := by
  rw [Ψ.chainValue_single hP, Ψ.chainValue_single hP]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  refine congrArg (CategoryStruct.comp _) ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (fun f => CategoryStruct.comp f _) (((Ψ.app W hW).map_comp _ _).symm.trans
    (congrArg (Ψ.app W hW).map ((SkeinCat.proj k θ W).map_comp _ _).symm))

omit [T2Space M] in
/-- Consecutive values over one member whose diagrams compose. -/
theorem chainValue_single_comp_eq {hX : ∀ a ∈ X.pts, a.1.proj ∈ W}
    {hY : ∀ a ∈ Y.pts, a.1.proj ∈ W} {hZ : ∀ a ∈ Z.pts, a.1.proj ∈ W}
    (T₀ : SurfaceDiagram W (X.restrict W hX) (Y.restrict W hY))
    (T₁ : SurfaceDiagram W (Y.restrict W hY) (Z.restrict W hZ))
    (T : SurfaceDiagram W (X.restrict W hX) (Z.restrict W hZ))
    (h : T₀.toHom k ≫ T₁.toHom k = T.toHom k) :
    Ψ.chainValue hP (.cons W hW hX hY T₀ (.nil Y)) ≫
        Ψ.chainValue hP (.cons W hW hY hZ T₁ (.nil Z)) =
      Ψ.chainValue hP (.cons W hW hX hZ T (.nil Z)) := by
  rw [Ψ.chainValue_single_comp hP, h, Ψ.chainValue_single hP]
  rfl

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] [T2Space M] [IsOrientedAtlas M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [MonoidalCategory C] [RightRigidCategory C] in
/-- Boundaries with one cylinder lie over the same open subsets. -/
theorem mem_of_cylinder_eq (h : X.cylinder = Y.cylinder) {O : Opens M}
    (hX : ∀ a ∈ X.pts, a.1.proj ∈ O) : ∀ a ∈ Y.pts, a.1.proj ∈ O := fun a ha => by
  obtain ⟨a', ha', e, -⟩ := SurfaceBoundary.exists_framing_smul h.symm ha
  exact e ▸ hX a' ha'

/-- The comparison between the values at two boundaries with one cylinder. -/
def link (h : X.cylinder = Y.cylinder) : Ψ.base hP X ⟶ Ψ.base hP Y :=
  Ψ.chainValue hP (.cons (baseMember hP X) (baseMember_mem hP X) (mem_baseMember hP X)
    (mem_of_cylinder_eq h (mem_baseMember hP X))
    ((X.restrict _ (mem_baseMember hP X)).exists_figure_eq_cylinder
      (Y.restrict _ (mem_of_cylinder_eq h (mem_baseMember hP X))) h).choose (.nil Y))

/-- The comparison is the value of vertical ribbons over any member. -/
theorem link_eq (h : X.cylinder = Y.cylinder) {hX : ∀ a ∈ X.pts, a.1.proj ∈ W}
    {hY : ∀ a ∈ Y.pts, a.1.proj ∈ W}
    (R : SurfaceDiagram W (X.restrict W hX) (Y.restrict W hY)) (hR : R.figure = X.cylinder) :
    Ψ.chainValue hP (.cons W hW hX hY R (.nil Y)) = Ψ.link hP h := by
  obtain ⟨V, hV, hXV, h₁, h₂⟩ := exists_below X hP hW hX (mem_baseMember hP X)
  obtain ⟨R', hR'⟩ := (X.restrict V hXV).exists_figure_eq_cylinder
    (Y.restrict V (mem_of_cylinder_eq h hXV)) h
  have e₁ := Ψ.chainValue_single_congr hP hW (hX := fun a ha => h₁ (hXV a ha))
    (hY := fun a ha => h₁ (mem_of_cylinder_eq h hXV a ha)) (R'.inclusion h₁) R
    (hR.trans hR'.symm)
  have e₂ := Ψ.chainValue_single_congr hP (baseMember_mem hP X)
    (hX := fun a ha => h₂ (hXV a ha)) (hY := fun a ha => h₂ (mem_of_cylinder_eq h hXV a ha))
    (R'.inclusion h₂) ((X.restrict _ (mem_baseMember hP X)).exists_figure_eq_cylinder
      (Y.restrict _ (mem_of_cylinder_eq h (mem_baseMember hP X))) h).choose
    (((X.restrict _ (mem_baseMember hP X)).exists_figure_eq_cylinder
      (Y.restrict _ (mem_of_cylinder_eq h (mem_baseMember hP X))) h).choose_spec.trans hR'.symm)
  exact (e₁.symm.trans (Ψ.chainValue_inclusion hP hV hXV (mem_of_cylinder_eq h hXV) hW h₁ R')).trans
    ((Ψ.chainValue_inclusion hP hV hXV (mem_of_cylinder_eq h hXV) (baseMember_mem hP X) h₂
      R').symm.trans e₂)

/-- A boundary is compared with itself by the identity. -/
theorem link_self (h : X.cylinder = X.cylinder) : Ψ.link hP h = 𝟙 (Ψ.base hP X) := by
  set X' := X.restrict _ (mem_baseMember hP X)
  rw [← Ψ.link_eq hP (baseMember_mem hP X) h (SurfaceDiagram.verticals X')
    (SurfaceDiagram.isVertical_verticals X'), Ψ.chainValue_single hP,
    SkeinCat.homMk_eq_id k θ (SurfaceDiagram.isVertical_verticals X')]
  exact ((congrArg (CategoryStruct.comp _) ((congrArg (fun f => CategoryStruct.comp f _)
    ((Ψ.app _ (baseMember_mem hP X)).map_id _)).trans (Category.id_comp _)))).trans
      (Iso.hom_inv_id _)

/-- Comparisons compose. -/
theorem link_trans (h : X.cylinder = Y.cylinder) (h' : Y.cylinder = Z.cylinder) :
    Ψ.link hP h ≫ Ψ.link hP h' = Ψ.link hP (h.trans h') := by
  have hm := baseMember_mem hP X
  have hX := mem_baseMember hP X
  have hY := mem_of_cylinder_eq h hX
  have hZ := mem_of_cylinder_eq h' hY
  obtain ⟨R, hR⟩ := (X.restrict _ hX).exists_figure_eq_cylinder (Y.restrict _ hY) h
  obtain ⟨R', hR'⟩ := (Y.restrict _ hY).exists_figure_eq_cylinder (Z.restrict _ hZ) h'
  obtain ⟨R'', hR''⟩ := (X.restrict _ hX).exists_figure_eq_cylinder (Z.restrict _ hZ) (h.trans h')
  rw [← Ψ.link_eq hP hm h R hR, ← Ψ.link_eq hP hm h' R' hR',
    ← Ψ.link_eq hP hm (h.trans h') R'' hR'']
  exact Ψ.chainValue_single_comp_eq hP hm R R' R''
    (SurfaceRibbonCat.toHom_cylinder_comp k R hR R' R''
      (hR''.trans ((show (X.restrict _ hX).cylinder = (Y.restrict _ hY).cylinder from h).trans
        hR'.symm)))

/-- The values of diagrams with one figure commute with the comparisons. -/
theorem chainValue_single_comp_link {X' Y' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {hX : ∀ a ∈ X.pts, a.1.proj ∈ W} {hY : ∀ a ∈ Y.pts, a.1.proj ∈ W}
    {hX' : ∀ a ∈ X'.pts, a.1.proj ∈ W} {hY' : ∀ a ∈ Y'.pts, a.1.proj ∈ W}
    (T : SurfaceDiagram W (X.restrict W hX) (Y.restrict W hY))
    (T' : SurfaceDiagram W (X'.restrict W hX') (Y'.restrict W hY'))
    (h : T'.figure = T.figure) (h₁ : X.cylinder = X'.cylinder) (h₂ : Y.cylinder = Y'.cylinder) :
    Ψ.link hP h₁ ≫ Ψ.chainValue hP (.cons W hW hX' hY' T' (.nil Y')) =
      Ψ.chainValue hP (.cons W hW hX hY T (.nil Y)) ≫ Ψ.link hP h₂ := by
  obtain ⟨R, hR⟩ := (X.restrict W hX).exists_figure_eq_cylinder (X'.restrict W hX') h₁
  obtain ⟨R', hR'⟩ := (Y.restrict W hY).exists_figure_eq_cylinder (Y'.restrict W hY') h₂
  rw [← Ψ.link_eq hP hW h₁ R hR, ← Ψ.link_eq hP hW h₂ R' hR', Ψ.chainValue_single_comp hP,
    Ψ.chainValue_single_comp hP,
    SurfaceRibbonCat.toHom_comp_eq_of_figure_eq k T T' h R hR R' hR']

variable {S : SurfaceDiagram U A B} {a b c : ℝ} {l l' : List (Opens M × ℝ)}

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- A list of cuts has a slicing from every section at its start. -/
theorem exists_isSlicing : ∀ {l : List (Opens M × ℝ)} {a : ℝ}
    {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}, S.IsCutList P a l b → X.IsSection S.figure a →
    ∃ (Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (L : SurfaceChain P X Z),
      L.IsSlicing S a l ∧ Z.IsSection S.figure b
  | [], a, X, h, hX => by
    obtain rfl : a = b := h
    exact ⟨X, .nil X, trivial, hX⟩
  | (W, c) :: l, a, X, ⟨hW, h0, hac, hc, ha, hcc, hover, h⟩, hX => by
    obtain ⟨Y, hY⟩ := hcc.exists_isSection ⟨h0.trans hac.le, hc⟩
    have hmem : ∀ {t : ℝ} {V : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}, V.IsSection S.figure t →
        t ∈ Icc a c → ∀ p ∈ V.pts, p.1.proj ∈ W := by
      intro t V hV ht p hp
      have hz : (((p.1.proj, t), (0, 0, (1 : ℝ) * outward p.2.2),
          ((1 : ℝ) * (p.1.snd : ℝ × ℝ).1, (1 : ℝ) * (p.1.snd : ℝ × ℝ).2, (0 : ℝ)), p.2.1) :
            (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ {z | z ∈ S.figure.1 ∧ z.1.2 = t} := by
        rw [hV]
        exact ⟨p, hp, t, rfl, 1, one_pos, 1, one_pos, 0, rfl⟩
      exact hover _ (S.fst_mem_support_of_mem_figure hz.1) ht
    obtain ⟨T, hT⟩ := S.exists_figure_eq_slabPart ha hcc h0 hac hc (W := W) hover
      (X := X.restrict W (hmem hX ⟨le_rfl, hac.le⟩)) (Y := Y.restrict W (hmem hY ⟨hac.le, le_rfl⟩))
      hX hY
    obtain ⟨Z, L, hL, hZ⟩ := exists_isSlicing h hY
    exact ⟨Z, .cons W hW _ _ T L, ⟨rfl, hT, hL⟩, hZ⟩

/-- **The values of two slicings along one list agree**, up to the comparisons at the ends. -/
theorem chainValue_isSlicing_eq : ∀ {l : List (Opens M × ℝ)} {a : ℝ}
    {X Z X' Z' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {L : SurfaceChain P X Z}
    {L' : SurfaceChain P X' Z'}, S.IsCutList P a l b → L.IsSlicing S a l →
    L'.IsSlicing S a l → ∀ (h₁ : X.cylinder = X'.cylinder) (h₂ : Z.cylinder = Z'.cylinder),
    Ψ.link hP h₁ ≫ Ψ.chainValue hP L' = Ψ.chainValue hP L ≫ Ψ.link hP h₂
  | [], a, _, _, _, _, .nil _, .nil _, _, _, _, h₁, h₂ => by
    simp only [chainValue, Category.comp_id, Category.id_comp]
  | (W, c) :: l, a, X, Z, X', Z', .cons (Y := Y) W₁ hW₁ hX₁ hY₁ T L,
      .cons (Y := Y') W₂ hW₂ hX₂ hY₂ T' L', ⟨_, _, hac, _, _, _, _, h⟩, hL, hL', h₁, h₂ => by
    obtain ⟨rfl, hT, hL⟩ := hL
    obtain ⟨rfl, hT', hL'⟩ := hL'
    have hY : Y.cylinder = Y'.cylinder :=
      SurfaceBoundary.IsSection.cylinder_eq (T.isSection_of_figure_eq_slabPart hac hT).2
        (T'.isSection_of_figure_eq_slabPart hac hT').2
    have e := Ψ.chainValue_single_comp_link hP hW₁ T T' (hT'.trans hT.symm) h₁ hY
    have ih := chainValue_isSlicing_eq h hL hL' hY h₂
    show Ψ.link hP h₁ ≫ _ = _
    rw [show Ψ.chainValue hP (SurfaceChain.cons W₂ hW₂ hX₂ hY₂ T' L') =
        Ψ.chainValue hP ((SurfaceChain.cons W₂ hW₂ hX₂ hY₂ T' (.nil Y')).append L') from rfl,
      show Ψ.chainValue hP (SurfaceChain.cons W₂ hW₁ hX₁ hY₁ T L) =
        Ψ.chainValue hP ((SurfaceChain.cons W₂ hW₁ hX₁ hY₁ T (.nil Y)).append L) from rfl,
      Ψ.chainValue_append hP, Ψ.chainValue_append hP, ← Category.assoc, e, Category.assoc, ih,
      Category.assoc]
  | [], _, _, _, _, _, .cons _ _ _ _ _ _, _, _, h, _, _, _ => h.elim
  | [], _, _, _, _, _, .nil _, .cons _ _ _ _ _ _, _, _, h, _, _ => h.elim
  | _ :: _, _, _, _, _, _, .nil _, _, _, h, _, _, _ => h.elim
  | _ :: _, _, _, _, _, _, .cons _ _ _ _ _ _, .nil _, _, _, h, _, _ => h.elim

variable (hX : X.IsSection S.figure a) (hZ : Z.IsSection S.figure b)

/-- The value of a list of cuts between sections at its ends. -/
def cutValue (h : S.IsCutList P a l b) : Ψ.base hP X ⟶ Ψ.base hP Z :=
  Ψ.chainValue hP (exists_isSlicing h hX).choose_spec.choose ≫
    Ψ.link hP ((exists_isSlicing h hX).choose_spec.choose_spec.2.cylinder_eq hZ)

/-- Every slicing computes the value of a list of cuts. -/
theorem chainValue_eq_cutValue (h : S.IsCutList P a l b) {L : SurfaceChain P X Z}
    (hL : L.IsSlicing S a l) : Ψ.chainValue hP L = Ψ.cutValue hP hX hZ h := by
  have e := Ψ.chainValue_isSlicing_eq hP h (exists_isSlicing h hX).choose_spec.choose_spec.1 hL
    rfl ((exists_isSlicing h hX).choose_spec.choose_spec.2.cylinder_eq hZ)
  rw [Ψ.link_self hP, Category.id_comp] at e
  exact e

/-- The value of a list of cuts does not depend on the sections at its ends. -/
theorem link_comp_cutValue {X' Z' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (hX' : X'.IsSection S.figure a) (hZ' : Z'.IsSection S.figure b) (h : S.IsCutList P a l b) :
    Ψ.link hP (hX.cylinder_eq hX') ≫ Ψ.cutValue hP hX' hZ' h =
      Ψ.cutValue hP hX hZ h ≫ Ψ.link hP (hZ.cylinder_eq hZ') := by
  have e := Ψ.chainValue_isSlicing_eq hP h (exists_isSlicing h hX).choose_spec.choose_spec.1
    (exists_isSlicing h hX').choose_spec.choose_spec.1 (hX.cylinder_eq hX')
    ((exists_isSlicing h hX).choose_spec.choose_spec.2.cylinder_eq
      (exists_isSlicing h hX').choose_spec.choose_spec.2)
  simp only [cutValue, Category.assoc]
  rw [← Category.assoc, e, Category.assoc, Ψ.link_trans hP, Ψ.link_trans hP]

/-- **The value of lists of cuts is multiplicative.** -/
theorem cutValue_append {l₁ l₂ : List (Opens M × ℝ)} (hY : Y.IsSection S.figure c)
    (h₁ : S.IsCutList P a l₁ c) (h₂ : S.IsCutList P c l₂ b) (h : S.IsCutList P a (l₁ ++ l₂) b) :
    Ψ.cutValue hP hX hZ h = Ψ.cutValue hP hX hY h₁ ≫ Ψ.cutValue hP hY hZ h₂ := by
  have hcat : ∀ {l₁ : List (Opens M × ℝ)} {a : ℝ} {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
      {L₁ : SurfaceChain P X Y} {L₂ : SurfaceChain P Y Z}, S.IsCutList P a l₁ c →
      L₁.IsSlicing S a l₁ → L₂.IsSlicing S c l₂ → (L₁.append L₂).IsSlicing S a (l₁ ++ l₂) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro a X Y Z L₁ L₂ hl h1 h2
      obtain rfl : a = c := hl
      cases L₁ with
      | nil => exact h2
      | cons => exact h1.elim
    | cons p l ih =>
      intro a X Y Z L₁ L₂ hl h1 h2
      cases L₁ with
      | nil => exact h1.elim
      | cons W hW hXW hYW T L =>
        obtain ⟨W', c'⟩ := p
        exact ⟨h1.1, h1.2.1, ih hl.2.2.2.2.2.2.2 h1.2.2 h2⟩
  obtain ⟨Y', L₁, hL₁, hY'⟩ := exists_isSlicing h₁ hX
  obtain ⟨Z', L₂, hL₂, hZ'⟩ := exists_isSlicing h₂ hY'
  have e := Ψ.chainValue_eq_cutValue hP hX hZ' h (hcat h₁ hL₁ hL₂)
  have e₁ := Ψ.chainValue_eq_cutValue hP hX hY' h₁ hL₁
  have e₂ := Ψ.chainValue_eq_cutValue hP hY' hZ' h₂ hL₂
  have k₁ := Ψ.link_comp_cutValue hP hX hY' hX hY h₁
  have k₂ := Ψ.link_comp_cutValue hP hY' hZ' hY hZ h₂
  have k := Ψ.link_comp_cutValue hP hX hZ' hX hZ h
  rw [Ψ.link_self hP, Category.id_comp] at k₁ k
  rw [k, ← e, Ψ.chainValue_append hP, e₁, e₂, k₁, Category.assoc, Category.assoc, k₂]

/-- The value of one slab is the value of any diagram with its figure. -/
theorem cutValue_singleton {hXW : ∀ p ∈ X.pts, p.1.proj ∈ W} {hZW : ∀ p ∈ Z.pts, p.1.proj ∈ W}
    (T : SurfaceDiagram W (X.restrict W hXW) (Z.restrict W hZW))
    (hT : T.figure = S.figure.slabPart a b) (h : S.IsCutList P a [(W, b)] b) :
    Ψ.cutValue hP hX hZ h = Ψ.chainValue hP (.cons W h.1 hXW hZW T (.nil Z)) :=
  (Ψ.chainValue_eq_cutValue hP hX hZ h (L := .cons W h.1 hXW hZW T (.nil Z)) ⟨rfl, hT, trivial⟩).symm

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] [T2Space M] in
/-- A section over a height in a slab lies over the open sets that contain the slab. -/
theorem _root_.RibbonGraphB.SurfaceBoundary.IsSection.mem_of_slab {O : Opens M} {t : ℝ}
    (hX : X.IsSection S.figure t) (hO : ∀ x ∈ S.support, x.2 ∈ Icc a b → x.1 ∈ O)
    (ht : t ∈ Icc a b) : ∀ p ∈ X.pts, p.1.proj ∈ O := fun p hp => by
  have hz : (((p.1.proj, t), (0, 0, (1 : ℝ) * outward p.2.2),
      ((1 : ℝ) * (p.1.snd : ℝ × ℝ).1, (1 : ℝ) * (p.1.snd : ℝ × ℝ).2, (0 : ℝ)), p.2.1) :
        (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ {z | z ∈ S.figure.1 ∧ z.1.2 = t} := by
    rw [hX]
    exact ⟨p, hp, t, rfl, 1, one_pos, 1, one_pos, 0, rfl⟩
  exact hO _ (S.fst_mem_support_of_mem_figure hz.1) ht

/-- **A slab absorbs the finer cuts inside its member.** -/
theorem cutValue_absorb : ∀ {l : List (Opens M × ℝ)} {a : ℝ}
    {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hX : X.IsSection S.figure a),
    (∀ p ∈ l, p.1 ≤ W) → ∀ (h : S.IsCutList P a l b) (h' : S.IsCutList P a [(W, b)] b),
    Ψ.cutValue hP hX hZ h = Ψ.cutValue hP hX hZ h'
  | [], a, _, _, _, h, h' => absurd (show a = b from h) (ne_of_lt h'.2.2.1)
  | (W₁, c) :: l, a, X, hX, hle, h, h' => by
    obtain ⟨hW₁, h0, hac, hc1, hca, hcc, hover₁, hl⟩ := id h
    obtain ⟨hW, -, hab, hb1, -, hcb, hover, -⟩ := h'
    have hcb' := hl.le
    obtain ⟨Y, hY⟩ := hcc.exists_isSection ⟨h0.trans hac.le, hc1⟩
    have hXW := hX.mem_of_slab hover ⟨le_rfl, hab.le⟩
    have hYW := hY.mem_of_slab hover ⟨hac.le, hcb'⟩
    have hZW := hZ.mem_of_slab hover ⟨hab.le, le_rfl⟩
    have hX₁ := hX.mem_of_slab hover₁ ⟨le_rfl, hac.le⟩
    have hY₁ := hY.mem_of_slab hover₁ ⟨hac.le, le_rfl⟩
    obtain ⟨T₁, hT₁⟩ := S.exists_figure_eq_slabPart hca hcc h0 hac hc1 (W := W₁) hover₁
      (X := X.restrict W₁ hX₁) (Y := Y.restrict W₁ hY₁) hX hY
    have hh : W₁ ≤ W := hle _ List.mem_cons_self
    have h₁ : S.IsCutList P a [(W₁, c)] c := ⟨hW₁, h0, hac, hc1, hca, hcc, hover₁, rfl⟩
    have h₂ : S.IsCutList P a [(W, c)] c :=
      ⟨hW, h0, hac, hc1, hca, hcc, fun x hx hxI => hover x hx ⟨hxI.1, hxI.2.trans hcb'⟩, rfl⟩
    have e₁ : Ψ.cutValue hP hX hY h₁ = Ψ.cutValue hP hX hY h₂ := by
      rw [Ψ.cutValue_singleton hP hX hY T₁ hT₁ h₁,
        Ψ.cutValue_singleton hP hX hY (hXW := fun p hp => hh (hX₁ p hp))
          (hZW := fun p hp => hh (hY₁ p hp)) (T₁.inclusion hh) hT₁ h₂]
      exact (Ψ.chainValue_inclusion hP hW₁ hX₁ hY₁ hW hh T₁).symm
    rw [show Ψ.cutValue hP hX hZ h = _ from
      Ψ.cutValue_append hP hX hZ (l₁ := [(W₁, c)]) (l₂ := l) hY h₁ hl h, e₁]
    rcases hcb'.eq_or_lt with rfl | hlt
    · obtain rfl : l = [] := by
        cases l with
        | nil => rfl
        | cons p l =>
          obtain ⟨-, -, hlt, -, -, -, -, h''⟩ := hl
          exact absurd (hlt.trans_le h''.le) (lt_irrefl _)
      exact (Ψ.cutValue_append hP hX hZ (l₁ := [(W, c)]) (l₂ := []) hY h₂ hl
        ⟨hW, h0, hab, hb1, hca, hcb, hover, rfl⟩).symm
    · have h₃ : S.IsCutList P c [(W, b)] b := ⟨hW, h0.trans hac.le, hlt, hb1, hcc, hcb,
        fun x hx hxI => hover x hx ⟨hac.le.trans hxI.1, hxI.2⟩, rfl⟩
      rw [cutValue_absorb hY (fun p hp => hle p (List.mem_cons_of_mem _ hp)) hl h₃]
      obtain ⟨T₀, hT₀⟩ := S.exists_figure_eq_slabPart hca hcc h0 hac hc1 (W := W) h₂.2.2.2.2.2.2.1
        (X := X.restrict W hXW) (Y := Y.restrict W hYW) hX hY
      obtain ⟨T₂, hT₂⟩ := S.exists_figure_eq_slabPart hcc hcb (h0.trans hac.le) hlt hb1 (W := W)
        h₃.2.2.2.2.2.2.1 (X := Y.restrict W hYW) (Y := Z.restrict W hZW) hY hZ
      obtain ⟨T, hT⟩ := S.exists_figure_eq_slabPart hca hcb h0 hab hb1 (W := W) hover
        (X := X.restrict W hXW) (Y := Z.restrict W hZW) hX hZ
      rw [Ψ.cutValue_singleton hP hX hY T₀ hT₀, Ψ.cutValue_singleton hP hY hZ T₂ hT₂]
      refine Eq.trans ?_ (Ψ.cutValue_singleton hP hX hZ T hT _).symm
      exact Ψ.chainValue_single_comp_eq hP hW T₀ T₂ T
        (SurfaceRibbonCat.toHom_comp_of_slabPart k hac hlt hT₀ hT₂ hT)

/-- **Refining a list of cuts keeps its value.** -/
theorem cutValue_refines : ∀ {l l' : List (Opens M × ℝ)} {a : ℝ}
    {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hX : X.IsSection S.figure a)
    (h : S.IsCutList P a l b) (h' : S.IsCutList P a l' b), SlabRefines l l' →
    Ψ.cutValue hP hX hZ h' = Ψ.cutValue hP hX hZ h
  | [], _, a, _, _, _, _, hr => by
    obtain rfl := hr
    rfl
  | (W, c) :: l, l', a, X, hX, h, h', hr => by
    obtain ⟨hW, h0, hac, hc1, hca, hcc, hover, hl⟩ := h
    obtain ⟨l₁, W', l₂, rfl, hle, hr₂⟩ := hr
    obtain ⟨Y, hY⟩ := hcc.exists_isSection ⟨h0.trans hac.le, hc1⟩
    obtain ⟨hl₁, hl₂⟩ := h'.split
    have hs : S.IsCutList P a [(W, c)] c := ⟨hW, h0, hac, hc1, hca, hcc, hover, rfl⟩
    have happ : l₁ ++ (W', c) :: l₂ = (l₁ ++ [(W', c)]) ++ l₂ := by simp
    have key : ∀ {m : List (Opens M × ℝ)} (e : l₁ ++ (W', c) :: l₂ = m)
        (hm : S.IsCutList P a m b),
        Ψ.cutValue hP hX hZ h' = Ψ.cutValue hP hX hZ hm := by
      rintro m rfl hm
      rfl
    rw [key happ (hl₁.append hl₂), Ψ.cutValue_append hP hX hZ hY hl₁ hl₂ _,
      Ψ.cutValue_absorb hP hY hX hle hl₁ hs, cutValue_refines hY hl hl₂ hr₂]
    exact (Ψ.cutValue_append hP hX hZ (l₁ := [(W, c)]) hY hs hl _).symm

end SkeinSystem

end RibbonGraphB

end
