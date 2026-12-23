/-
An embedding that carries an open set of a surface onto another induces an isomorphism of their
skein categories.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Invariance
import Canon.Lemmas.RibbonGraph.Surface.CubeValues
import Canon.Lemmas.RibbonGraph.Surface.EmbeddingIsotopy

/-!
# The skein category does not depend on the surrounding surface

Let the orientation-preserving embedding `f` of `M` into `N` carry the open set `U` onto `V`.
Boundaries, diagrams, stacks, vertical ribbons, cubes and isotopies over `V` all come from `U`,
so the induced functor of skein categories has a linear inverse. In particular the skein category
of an open subset does not depend on whether it is seen as a surface of its own.

## Main statements

* `RibbonGraphB.SurfaceDiagram.isCubeRelation_of_map`: cube relations pull back.
* `RibbonGraphB.SkeinCat.exists_inverse_induced`: the strict inverse of the induced functor.
* `RibbonGraphB.SkeinCat.isEquivalence_induced`: it is an equivalence.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] in
/-- Maps of space that agree near the cube carry a figure of the cube to the same figure. -/
theorem Figure.push_congr {ε ε' : ℝ × ℝ × ℝ → N × ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ε =ᶠ[𝓝 x] ε') (T : Figure C)
    (h₁ : ∀ z ∈ T.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (h₂ : ∀ w ∈ T.2, ∀ q, w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) : T.push ε = T.push ε' := by
  refine Prod.ext (image_congr fun z hz => ?_) (image_congr fun w hw => ?_)
  · rw [(h _ (h₁ z hz)).self_of_nhds, spaceDeriv_congr (h _ (h₁ z hz)),
      spaceDeriv_congr (h _ (h₁ z hz))]
  · exact Prod.ext (funext fun q => (h _ (h₂ w hw q)).self_of_nhds) rfl

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {f : M → N} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hinj : Function.Injective f)
  (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
  {U : Opens M} {V : Opens N}

include hf hinj hdet in
/-- A cube of `V` is, near itself, the image of a cube of `U`. -/
theorem IsSurfaceCube.exists_map_eq [Nonempty M] (hsurj : ∀ q ∈ V, ∃ p ∈ U, f p = q)
    {ε : ℝ × ℝ × ℝ → N × ℝ} (hε : IsSurfaceCube V ε) :
    ∃ ε' : ℝ × ℝ × ℝ → M × ℝ, IsSurfaceCube U ε' ∧
      ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ε =ᶠ[𝓝 x] fun y => (f (ε' y).1, (ε' y).2) := by
  obtain ⟨h1, h2, h3, h4⟩ := hε
  set O : Set (ℝ × ℝ × ℝ) := (fun x => (ε x).1) ⁻¹' range f with hO
  have hOo : IsOpen O := (isOpen_range_embedding hf hdet).preimage h1.continuous
  obtain ⟨δ, hδ, hOδ⟩ := isCompact_Icc.exists_thickening_subset_open hOo
    (show Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ O from fun x hx => by
      obtain ⟨p, -, hp⟩ := hsurj _ (h4 x hx).1
      exact ⟨p, hp⟩)
  obtain ⟨ρ, hρ, hρI, hρid⟩ := exists_smooth_retraction hδ
  have hnear : ∀ s, ∃ u ∈ Icc (0 : ℝ) 1, dist (ρ s) u < δ := fun s => by
    obtain ⟨l, r⟩ := hρI s
    refine ⟨max 0 (min 1 (ρ s)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    rcases max_cases 0 (min 1 (ρ s)) with h | h <;> rcases min_cases 1 (ρ s) with h' | h' <;>
      constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  set r : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (ρ x.1, ρ x.2.1, ρ x.2.2) with hr
  have hrs : ContDiff ℝ ∞ r := (hρ.comp contDiff_fst).prodMk
    ((hρ.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (hρ.comp (contDiff_snd.comp contDiff_snd)))
  have hrO : ∀ x, r x ∈ O := fun x => by
    obtain ⟨a, ha, ha'⟩ := hnear x.1
    obtain ⟨b, hb, hb'⟩ := hnear x.2.1
    obtain ⟨c, hc, hc'⟩ := hnear x.2.2
    refine hOδ (Metric.mem_thickening_iff.2 ⟨(a, b, c), ⟨⟨ha.1, hb.1, hc.1⟩,
      ⟨ha.2, hb.2, hc.2⟩⟩, ?_⟩)
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_lt ha' (max_lt hb' hc')
  have hrid : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, r =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [(continuous_fst.tendsto x).eventually (hρid x.1 ⟨hx.1.1, hx.2.1⟩),
      ((continuous_fst.comp continuous_snd).tendsto x).eventually
        (hρid x.2.1 ⟨hx.1.2.1, hx.2.2.1⟩),
      ((continuous_snd.comp continuous_snd).tendsto x).eventually
        (hρid x.2.2 ⟨hx.1.2.2, hx.2.2.2⟩)] with y e1 e2 e3
    exact Prod.ext e1 (Prod.ext e2 e3)
  set ε' : ℝ × ℝ × ℝ → M × ℝ := fun x => (invFun f (ε (r x)).1, (ε (r x)).2) with hε'
  have hfε : ∀ x, ((f (ε' x).1, (ε' x).2) : N × ℝ) = ε (r x) := fun x =>
    Prod.ext (invFun_eq (hrO x)) rfl
  have heq : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ε =ᶠ[𝓝 x] fun y => (f (ε' y).1, (ε' y).2) :=
    fun x hx => (hrid x hx).mono fun y hy => by
      show ε y = (f (ε' y).1, (ε' y).2)
      rw [hfε, hy, id_eq]
  have hval : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ε x = (f (ε' x).1, (ε' x).2) :=
    fun x hx => (heq x hx).self_of_nhds
  have hs1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun x => (ε' x).1 :=
    (contMDiffOn_invFun hf hinj hdet).comp_contMDiff (h1.comp hrs.contMDiff) hrO
  refine ⟨ε', ⟨hs1, h2.comp hrs, fun x hx y hy h => h3 hx hy ?_,
    fun x hx => ⟨?_, ?_, ?_⟩⟩, heq⟩
  · rw [hval x hx, hval y hy, h]
  · obtain ⟨p, hp, hpx⟩ := hsurj _ (h4 x hx).1
    rw [hval x hx] at hpx
    rwa [← hinj hpx]
  · have := (h4 x hx).2.1
    rwa [hval x hx] at this
  · have h := (h4 x hx).2.2
    simp only [spaceDeriv_congr (heq x hx)] at h
    simp only [spaceDeriv_map (g := ε') (x := x) (hf.mdifferentiableAt (by simp))
      (hs1.mdifferentiableAt (by simp)), det3_mapDeriv] at h
    exact pos_of_mul_pos_right h (hdet _).le

variable [MonoidalCategory C] [RightRigidCategory C] [IsOrientedAtlas M] [IsOrientedAtlas N]

include hf hinj hdet in
/-- Diagrams over `U` whose images have the figures of diagrams over `V` that vanish in a cube
vanish in a cube. -/
theorem SurfaceDiagram.isCubeRelation_of_map [BraidedCategory C] [Preadditive C] (k : Type w)
    [CommRing k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
    (hsurj : ∀ q ∈ V, ∃ p ∈ U, f p = q) {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} {n : ℕ} {c : Fin n → k}
    {S : Fin n → SurfaceDiagram U A B} {T : Fin n → SurfaceDiagram V X Y}
    (hST : ∀ i, (S i).figure.map f = (T i).figure)
    (h : SurfaceDiagram.IsCubeRelation k θ c T) : SurfaceDiagram.IsCubeRelation k θ c S := by
  obtain ⟨hθ, ε, P, Q, D, hε, h1, h2, h3⟩ := h
  have : Nonempty M := by
    obtain ⟨p, -⟩ := hsurj _ (hε.2.2.2 0 ⟨le_rfl, zero_le_one⟩).1
    exact ⟨p⟩
  obtain ⟨ε', hε', heq⟩ := hε.exists_map_eq hf hinj hdet hsurj
  have hK : ∀ p ∈ ε' '' Icc (0 : ℝ × ℝ × ℝ) 1, p.1 ∈ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hε'.2.2.2 x hx).1
  have hi : (fun p : M × ℝ => (f p.1, p.2)) '' (ε' '' Icc (0 : ℝ × ℝ × ℝ) 1) =
      ε '' Icc (0 : ℝ × ℝ × ℝ) 1 := by
    rw [image_image]
    exact image_congr fun x hx => (heq x hx).self_of_nhds.symm
  choose E E' hdef hfig h1 using h1
  refine ⟨hθ, ε', P, Q, D, hε',
    fun i => ⟨E i, E' i, hdef i, hfig i, SurfaceFigure.map_injective hinj hdet ?_⟩,
    fun i j => SurfaceFigure.map_injective hinj hdet ?_, h3⟩
  · rw [← SurfaceFigure.inside_map hinj.injOn (S i).fst_mem_of_mem_figure
      (S i).fst_mem_of_mem_figure_snd hK, hi, hST, h1,
      Figure.push_congr heq _ (E i).mem_Icc_of_mem_figure.1 (E i).mem_Icc_of_mem_figure.2,
      Figure.push_map (fun p => hf.mdifferentiableAt (by simp))
        fun x => hε'.1.mdifferentiableAt (by simp)]
  · rw [← SurfaceFigure.outside_map hinj.injOn (S i).fst_mem_of_mem_figure
      (S i).fst_mem_of_mem_figure_snd hK, ← SurfaceFigure.outside_map hinj.injOn
      (S j).fst_mem_of_mem_figure (S j).fst_mem_of_mem_figure_snd hK, hi, hST, hST, h2 i j]

namespace SkeinCat

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- Diagrams with one figure between equal boundaries give equal morphisms. -/
theorem homMk_heq_of_figure_eq [T2Space M] {A B A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (hA : A = A') (hB : B = B') {S : SurfaceDiagram U A B} {S' : SurfaceDiagram U A' B'}
    (h : S'.figure = S.figure) : HEq (homMk k θ S) (homMk k θ S') := by
  subst hA hB
  exact heq_of_eq (homMk_eq_of_figure_eq k θ h)

variable (hθ : TensorCat.IsRibbon θ) [T2Space N] (hV : ∀ p ∈ U, f p ∈ V)
  (hsurj : ∀ q ∈ V, ∃ p ∈ U, f p = q)

include hf hinj hdet hθ hsurj in
/-- **The inverse of the induced functor.** For an embedding that carries `U` onto `V`, a linear
functor is a strict inverse of the induced functor of skein categories. -/
theorem exists_inverse_induced :
    ∃ G : SkeinCat k θ V ⥤ SkeinCat k θ U (C := C),
      (∀ {P Q : SkeinCat k θ V} (a b : P ⟶ Q), G.map (a + b) = G.map a + G.map b) ∧
      (∀ {P Q : SkeinCat k θ V} (r : k) (a : P ⟶ Q), G.map (r • a) = r • G.map a) ∧
      (induced k θ f hV hinj.injOn fun p _ => hdet p) ⋙ G = 𝟭 _ ∧
      G ⋙ (induced k θ f hV hinj.injOn fun p _ => hdet p) = 𝟭 _ := by
  have : T2Space M := T2Space.of_injective_continuous hinj hf.continuous
  have hd : ∀ p ∈ U, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p) :=
    fun p _ => injective_of_det_pos (hdet p)
  choose bd hbd using fun A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C =>
    A.exists_map_eq hinj hdet hV hsurj
  have hlift : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
      {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (_ : A.map f V hV hinj.injOn hd = X)
      (_ : B.map f V hV hinj.injOn hd = Y) (T : SurfaceDiagram V X Y),
      ∃ S : SurfaceDiagram U A B, S.figure.map f = T.figure := by
    intro X Y A B hX hY T
    subst hX hY
    exact T.exists_figure_map_eq hf hinj hdet hV hsurj
  choose pb hpb using fun {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} (T : SurfaceDiagram V X Y) =>
    hlift (hbd X) (hbd Y) T
  let o : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C → SkeinCat k θ U := fun X => obj k θ (bd X)
  let c : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}, SurfaceDiagram V X Y → (o X ⟶ o Y) :=
    fun T => homMk k θ (pb T)
  have hiso₁ : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
      {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (_ : A.map f V hV hinj.injOn hd = X)
      (_ : B.map f V hV hinj.injOn hd = Y) {S S' : SurfaceDiagram U A B}
      {T T' : SurfaceDiagram V X Y}, S.figure.map f = T.figure → S'.figure.map f = T'.figure →
      T.IsotopicB T' → S.SpaceIsotopic S' := by
    intro X Y A B hX hY S S' T T' hT hT' h
    subst hX hY
    exact SurfaceDiagram.isomorphic_of_map_isotopicB hf hinj hdet hV hsurj hT.symm hT'.symm h
  have h_stack : ∀ {X B Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} {F : SurfaceDiagram V X B}
      {G : SurfaceDiagram V B Y} {H : SurfaceDiagram V X Y},
      F.IsStack G H → c F ≫ c G = c H := by
    intro X B Y F G H h
    refine homMk_comp_homMk k θ ?_
    have hH : H.figure = F.figure.mapSpace (surfaceSqueeze false) ⊔
        G.figure.mapSpace (surfaceSqueeze true) := Prod.ext h.1 h.2
    have key : (pb H).figure = (pb F).figure.mapSpace (surfaceSqueeze false) ⊔
        (pb G).figure.mapSpace (surfaceSqueeze true) := by
      refine SurfaceFigure.map_injective hinj hdet ?_
      rw [SurfaceFigure.map_sup, ← SurfaceFigure.mapSpace_surfaceSqueeze_map,
        ← SurfaceFigure.mapSpace_surfaceSqueeze_map, hpb, hpb, hpb, hH]
    exact ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩
  have h_vert : ∀ {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} {E : SurfaceDiagram V X X},
      E.IsVertical → c E = 𝟙 (o X) := by
    intro X E h
    have key : (pb E).figure = (bd X).cylinder := by
      refine SurfaceFigure.map_injective hinj hdet ?_
      rw [hpb, h, ← (bd X).cylinder_map f V hV hinj.injOn hd, hbd]
    exact homMk_eq_id k θ key
  have h_cube : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} {n : ℕ} (a : Fin n → k)
      (T : Fin n → SurfaceDiagram V X Y), SurfaceDiagram.IsCubeRelation k θ a T →
        ∑ i, a i • c (T i) = 0 := fun a T h =>
    sum_smul_homMk_eq_zero k θ a _
      (SurfaceDiagram.isCubeRelation_of_map hf hinj hdet k θ hsurj (fun i => hpb (T i)) h)
  have h_iso : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} {T T' : SurfaceDiagram V X Y},
      T.Isomorphic T' → c T = c T' := fun {X Y _ _} h =>
    FurtherNotions.SurfaceDeformation.value_eq_of_isomorphic k hθ (v := c)
      (fun {a b} hab => homMk_eq_of_isomorphic k θ
        (hiso₁ (hbd X) (hbd Y) (hpb a) (hpb b) hab).isomorphic)
      (fun hab => sub_eq_zero.1 (by
        simpa [Fin.sum_univ_two, sub_eq_add_neg] using h_cube _ _ hab)) h
  set G := lift k θ o c h_iso h_stack h_vert h_cube with hG
  have : G.Additive := lift_additive k θ o c h_iso h_stack h_vert h_cube
  have := lift_linear k θ o c h_iso h_stack h_vert h_cube
  have := induced_additive k θ f hf hinj hdet hV (C := C)
  have hsmul : ∀ {P Q : SkeinCat k θ V} (r : k) (a : P ⟶ Q), G.map (r • a) = r • G.map a :=
    fun r a => G.map_smul r a
  refine ⟨G, fun a b => G.map_add, hsmul, ?_, ?_⟩
  · refine functor_ext k θ (fun a b => Functor.map_add _) (fun r a => ?_) (fun a b => rfl)
      (fun r a => rfl) (fun X => ?_) fun {X Y} T => ?_
    · rw [Functor.comp_map, induced_map_smul k θ f hf hinj hdet hV, hsmul]
      rfl
    · rw [Functor.comp_obj, induced_obj k θ f hf hinj hdet hV]
      exact congrArg (obj k θ) (SurfaceBoundary.map_injective f V hV hinj.injOn hd (hbd _))
    · rw [Functor.comp_map]
      refine (map_heq G (induced_obj k θ f hf hinj hdet hV X) (induced_obj k θ f hf hinj hdet hV Y)
        (induced_map_homMk k θ f hf hinj hdet hV T)).trans ?_
      rw [hG, lift_map_homMk]
      refine homMk_heq_of_figure_eq k θ (SurfaceBoundary.map_injective f V hV hinj.injOn hd (hbd _))
        (SurfaceBoundary.map_injective f V hV hinj.injOn hd (hbd _))
        (SurfaceFigure.map_injective hinj hdet ?_)
      rw [hpb, SurfaceDiagram.figure_map]
  · refine functor_ext k θ (fun a b => Functor.map_add _) (fun r a => ?_) (fun a b => rfl)
      (fun r a => rfl) (fun X => ?_) fun {X Y} T => ?_
    · rw [Functor.comp_map, hsmul, induced_map_smul k θ f hf hinj hdet hV]
      rfl
    · rw [Functor.comp_obj, hG, lift_obj]
      exact (induced_obj k θ f hf hinj hdet hV (bd X)).trans (congrArg (obj k θ) (hbd X))
    · rw [Functor.comp_map, hG, lift_map_homMk]
      refine (induced_map_homMk k θ f hf hinj hdet hV (pb T)).trans ?_
      exact homMk_heq_of_figure_eq k θ (hbd X) (hbd Y)
        ((hpb T).symm.trans ((pb T).figure_map f V hf hV hinj.injOn _).symm)

include hf hinj hdet hθ hsurj in
/-- An embedding that carries `U` onto `V` induces an equivalence of skein categories. -/
theorem isEquivalence_induced :
    (induced k θ f hV hinj.injOn fun p _ => hdet p :
      SkeinCat k θ U (C := C) ⥤ SkeinCat k θ V).IsEquivalence := by
  obtain ⟨G, -, -, h1, h2⟩ := exists_inverse_induced hf hinj hdet k θ hθ hV hsurj (C := C)
  exact (CategoryTheory.Equivalence.mk _ G (eqToIso h1.symm) (eqToIso h2)).isEquivalence_functor

end SkeinCat

end RibbonGraphB

end
