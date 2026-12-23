import Canon.Lemmas.FoundationalLemmas.TensorPresentable.NerveCompactness
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.SatakeTheory.IndCompletion.CardinalNerve
import Mathlib.CategoryTheory.Presentable.Basic

/-!
# Compact objects of nerves of categories

For a regular cardinal `κ` an object of a category is `κ`-compact in the nerve exactly when it is
`κ`-presentable.

## Main results

* `SatakeTheory.IndCompletion.isCardinalCompact_nerve`: presentable objects are compact.
* `SatakeTheory.IndCompletion.isCardinalCompact_nerve_iff_isCardinalPresentable`
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace SatakeTheory.IndCompletion

variable {D : Type (max u v)} [Category.{v} D]

/-- A `κ`-presentable object of a category is `κ`-compact in its nerve. -/
theorem isCardinalCompact_nerve {κ : Cardinal.{w}} [Fact κ.IsRegular] (X : D)
    [IsCardinalPresentable X κ] :
    SSet.IsCardinalCompact κ (X := nerve D) (nerveEquiv.symm X) := by
  intro K hK p c hf hc
  have := hf.1
  have : EssentiallySmall.{w} ((truncation 2).obj K).HomotopyCategory :=
    essentiallySmall_homotopyCategory
  have := isCardinalFiltered_homotopyCategory hf
  obtain ⟨a, α, ha, hl, hα⟩ := InfinityCat.exists_legs_of_cocone (coconeCylinder c)
    (ι₀_coconeCylinder c) (coconeApex c) (ι₁_coconeCylinder c)
  have hu := (InfinityCat.isColimitCocone_nerve_iff_of_legs (coconeCylinder c)
    (ι₀_coconeCylinder c) (by rw [← ha]; exact ι₁_coconeCylinder c) hl).1
      (by rw [← ha]; exact (isColimitCocone_nerve_iff_infinityCat c).1 hc)
  obtain ⟨hcol⟩ := (nonempty_isColimit_familyCocone_iff p α hα).2 hu
  refine CommaNerveCat.isWeakEquivalence_fst X (coconeHomotopy c) ?_
    (fun S _ s => hf.exists_homotopy_const (Cardinal.IsRegular.aleph0_le Fact.out) S s) p ?_ α
    (fun k => ?_) (fun f => ?_) fun k g g' h => ?_
  · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
    exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp))).trans ((ι₁_coconeCylinder c).trans (congrArg const ha))
  · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
    exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp))).trans (ι₀_coconeCylinder c)
  · rw [coconeHomotopy_eq_braiding_coconeCylinder]
    exact hl k
  · obtain ⟨j, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcol f
    obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective j
    exact ⟨k, g, hg⟩
  · obtain ⟨j, m, hm⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hcol
      (i := Truncated.HomotopyCategory.mk k) g g' h
    obtain ⟨k', rfl⟩ := Truncated.HomotopyCategory.mk_surjective j
    obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
    exact ⟨k', e, (congrArg (g ≫ ·) (homotopyFunctor_map p e)).symm.trans
      (hm.trans (congrArg (g' ≫ ·) (homotopyFunctor_map p e)))⟩

section Converse

open CommaNerveCat InfinityCat SSet.InitialVertex

variable (x : D) {K : SSet.{max u v}} (q : (Δ[1] : SSet.{max u v}) ⊗ K ⟶ nerve D) {a : D}

/-- If the elements over `{0} × K` are weakly equivalent to all of `x ↓ q`, then morphisms
`x ⟶ p k` with the same composite to `a` are not told apart by a function that is constant along
the edges of `K`. -/
theorem eq_of_isWeakEquivalence
    (h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ q = const (nerveEquiv.symm a))
    (p : K ⟶ nerve D) (hp : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ q = p)
    (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a)
    (hα : ∀ k : K _⦋0⦌, q.app _ ((yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v})), K.σ 0 k) :
      (Δ[1] ⊗ K : SSet.{max u v}) _⦋1⦌) = ComposableArrows.mk₁ (α k))
    (hw : SSet.IsWeakEquivalence (pullback.fst
      (comma.toProd (const (nerveEquiv.symm x) : (Δ[0] : SSet.{max u v}) ⟶ nerve D) q)
      (Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))))
    {T : Type (max u v)} (χ : ∀ k : K _⦋0⦌, (x ⟶ nerveEquiv (p.app _ k)) → T)
    (hχ : ∀ {k k' : K _⦋0⦌} (e : Edge k k') (g : x ⟶ nerveEquiv (p.app _ k)),
      χ k' (g ≫ nerve.homEquiv (e.map p)) = χ k g)
    {k : K _⦋0⦌} {g g' : x ⟶ nerveEquiv (p.app _ k)} (h : g ≫ α k = g' ≫ α k) :
    χ k g = χ k g' := by
  subst hp
  set P := comma.toProd (const (nerveEquiv.symm x) : (Δ[0] : SSet.{max u v}) ⟶ nerve D) q
  set j : (Δ[0] : SSet.{max u v}) ⊗ K ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) :=
    Δ[0] ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
  let p := lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ q
  obtain ⟨t, ht, htα, ht1⟩ := exists_total q h1 α hα
  -- the morphism of a vertex over `{0} × K`
  have hb : ∀ y : (pullback P j) _⦋0⦌, (base x q).app _ ((pullback.fst P j).app _ y) =
      (stdSimplex.obj₀Equiv.symm 0, ((pullback.snd P j).app _ y).2) := fun y =>
    (congrArg (fun χ : pullback P j ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) => (χ.app (op ⦋0⦌) y).2)
      pullback.condition).trans (Prod.ext (show (const (stdSimplex.obj₀Equiv.symm 0) :
        K ⟶ Δ[1]).app _ _ = _ from InitialVertex.const_app_zero _ _) rfl)
  have hm : ∀ y : (pullback P j) _⦋0⦌, ∃ m : x ⟶ nerveEquiv
      (p.app _ ((pullback.snd P j).app _ y).2),
        edge x q ((pullback.fst P j).app _ y) = ComposableArrows.mk₁ m := fun y =>
    exists_eq_mk₁ _ ((componentEdge (path x q) (ι₀_path x q) (ι₁_path x q) _).src_eq.trans
      (InitialVertex.const_app_zero _ _))
      (((componentEdge (path x q) (ι₀_path x q) (ι₁_path x q) _).tgt_eq.trans
        (congrArg (fun z => q.app (op ⦋0⦌) z) (hb y))).trans
          (Equiv.symm_apply_apply nerveEquiv _).symm)
  choose m hm using hm
  -- the function on these vertices, and its extension to all of `x ↓ q`
  let F : pullback P j ⟶ HigherCat.discrete.obj T :=
    HigherCat.discreteHomEquiv.symm (π₀.lift
      (fun y => χ ((pullback.snd P j).app _ y).2 (m y)) fun y y' e => by
        have he := elt_comp x q (e.map (pullback.fst P j))
        have h₁ : m y ≫ nerve.homEquiv ((e.map (pullback.snd P j ≫ snd _ _)).map p) = m y' := by
          refine mk₁_injective (Eq.trans ?_ ((congrArg ComposableArrows.mk₁ he).trans
            ((mk₁_elt x q _).trans (hm y'))))
          refine mk₁_comp_congr x ((hm y).symm.trans (mk₁_elt x q _).symm) ?_
          refine (mk₁_homEquiv_map _ _).trans (Eq.trans ?_ (mk₁_homEquiv_map _ _).symm)
          exact congrArg (fun f : pullback P j ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) =>
            q.app _ (f.app (op ⦋1⦌) e.edge).2) pullback.condition.symm
        rw [← h₁]
        exact (hχ _ _).symm)
  have := HigherCat.discrete_kanComplex T
  obtain ⟨G, hG⟩ := (hw (HigherCat.discrete.obj T)).1 F
  replace hG := eq_of_eqvGen_homotopy_discrete hG
  -- every morphism is that of a vertex over `{0} × K`
  let E : SSet.{max u v} := ((⊥ : (Δ[0] : SSet.{max u v}).Subcomplex) : SSet.{max u v})
  have hE : IsEmpty (E _⦋0⦌) := ⟨fun y => y.2.elim⟩
  have hE' : IsEmpty ((E ⊗ Δ[1] : SSet.{max u v}) _⦋0⦌) := ⟨fun y => hE.elim y.1⟩
  have hv : ∀ m₀ : x ⟶ nerveEquiv (p.app _ k), ∃ w : (arrows x q) _⦋0⦌,
      (base x q).app _ w = (stdSimplex.obj₀Equiv.symm 0, k) ∧
        edge x q w = ComposableArrows.mk₁ m₀ ∧ G.app _ w = χ k m₀ := fun m₀ => by
    obtain ⟨w, -, hw₀, hw', -⟩ := exists_nullhomotopy x q (v₀ := (stdSimplex.obj₀Equiv.symm 0, k))
      (fromOfIsEmptyVertices hE _) (fromOfIsEmptyVertices hE' _)
      (hom_ext_of_isEmpty_vertices hE _ _) (hom_ext_of_isEmpty_vertices hE _ _) m₀
      fun z => hE.elim z
    refine ⟨w, hw₀, hw', ?_⟩
    have hp : (const w : (Δ[0] : SSet.{max u v}) ⟶ arrows x q) ≫ P =
        lift (stdSimplex.isTerminalObj₀.from _) (const k) ≫ j := by
      refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      rw [Category.assoc, Category.assoc]
      simp only [j, whiskerLeft_snd, lift_snd_assoc]
      refine (const_comp _ _).trans (Eq.trans ?_ (const_comp _ _).symm)
      exact congrArg const (hw₀.trans (Prod.ext (show (const (stdSimplex.obj₀Equiv.symm 0) :
        K ⟶ Δ[1]).app _ k = _ from InitialVertex.const_app_zero _ _).symm rfl))
    let y := (pullback.lift _ _ hp).app _ (stdSimplex.obj₀Equiv.symm 0)
    have hy : (pullback.fst P j).app _ y = w :=
      (congrArg (fun f : (Δ[0] : SSet.{max u v}) ⟶ arrows x q => f.app (op ⦋0⦌) _)
        (pullback.lift_fst _ _ hp)).trans (InitialVertex.const_app_zero _ _)
    have hyk : ((pullback.snd P j).app _ y).2 = k :=
      (congrArg (fun f : (Δ[0] : SSet.{max u v}) ⟶ Δ[0] ⊗ K => (f.app (op ⦋0⦌) _).2)
        (pullback.lift_snd _ _ hp)).trans
          (InitialVertex.const_app_zero (X := Δ[0]) k (stdSimplex.obj₀Equiv.symm 0))
    have hmk : ∀ (l : K _⦋0⦌) (n : x ⟶ nerveEquiv (p.app _ l)), l = k →
        ComposableArrows.mk₁ n = ComposableArrows.mk₁ m₀ → χ l n = χ k m₀ := by
      rintro _ n rfl hn
      rw [mk₁_injective hn]
    have hF : F.app _ y = χ _ (m y) :=
      (HigherCat.discreteHomEquiv_mk F y).symm.trans
        (congrFun (Equiv.apply_symm_apply HigherCat.discreteHomEquiv _) _)
    rw [← hmk _ (m y) hyk ((hm y).symm.trans ((congrArg (edge x q) hy).trans hw')), ← hF, ← hG,
      ← hy]
    rfl
  -- it is connected to the composite with the morphism to `a`
  have hc : ∀ (m₀ : x ⟶ nerveEquiv (p.app _ k)) (w : (arrows x q) _⦋0⦌),
      (base x q).app _ w = (stdSimplex.obj₀Equiv.symm 0, k) → edge x q w = ComposableArrows.mk₁ m₀ →
        ∃ w₁ : (arrows x q) _⦋0⦌, (base x q).app _ w₁ = (stdSimplex.obj₀Equiv.symm 1, k) ∧
          edge x q w₁ = ComposableArrows.mk₁ (m₀ ≫ α k) ∧ G.app _ w = G.app _ w₁ := by
    intro m₀ w hw₀ hw'
    let M : (Δ[0] : SSet.{max u v}) ⊗ Δ[1] ⟶ Δ[1] ⊗ K := lift (snd _ _) (const k)
    have hM₀ : ι₀ ≫ M = const w ≫ base x q := by
      refine Eq.trans ?_ ((congrArg const hw₀).symm.trans (const_comp _ _).symm)
      exact CartesianMonoidalCategory.hom_ext _ _ (by ext; rfl) (by ext; rfl)
    have hM₁ : ι₁ ≫ M = const ((stdSimplex.obj₀Equiv.symm 1, k) :
        (Δ[1] ⊗ K : SSet.{max u v}) _⦋0⦌) :=
      CartesianMonoidalCategory.hom_ext _ _ (by ext; rfl) (by ext; rfl)
    have hqa : a = nerveEquiv (q.app _ ((stdSimplex.obj₀Equiv.symm 1, k) :
        (Δ[1] ⊗ K : SSet.{max u v}) _⦋0⦌)) := by
      have e := congrArg (fun f : K ⟶ nerve D => nerveEquiv (f.app (op ⦋0⦌) k)) h1
      refine Eq.trans ?_ (e.symm.trans (congrArg (fun z => nerveEquiv (q.app (op ⦋0⦌) z))
        (Prod.ext (show (const (stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]).app _ k = _ from
          InitialVertex.const_app_zero _ _) rfl)))
      exact ((congrArg nerveEquiv (InitialVertex.const_app_zero (Y := nerve D)
        (nerveEquiv.symm a) k)).trans (Equiv.apply_symm_apply _ _)).symm
    obtain ⟨w₁, L, hb₁, he₁, -, hL₀, hL₁⟩ := exists_nullhomotopy x q (const w) M hM₀ hM₁
      ((m₀ ≫ α k) ≫ eqToHom hqa) fun z => by
        refine Eq.trans ?_ (mk₁_comp_eq_self x _ _ (mk₁_eqToHom hqa)).symm
        refine (mk₁_comp_eq_self x _ _ (ht1 _ ?_)).symm.trans ?_
        · exact congrArg Prod.fst (InitialVertex.const_app_zero (X := Δ[0])
            (Y := (Δ[1] ⊗ K : SSet.{max u v})) _ z)
        · refine congrArg ComposableArrows.mk₁ ((Category.assoc _ _ _).trans ?_)
          refine (congrArg (elt x q _ ≫ ·) (ht _)).trans ?_
          rw [← htα]
          exact elt_comp_eq x q t ((congrArg _ (InitialVertex.const_app_zero w z)).trans hw₀)
            ((congrArg _ (InitialVertex.const_app_zero w z)).trans hw')
    refine ⟨w₁, hb₁, he₁.trans (mk₁_comp_eq_self x _ _ (mk₁_eqToHom hqa)), ?_⟩
    refine (congrArg _ (InitialVertex.const_app_zero (X := Δ[0]) w
      (stdSimplex.obj₀Equiv.symm 0))).symm.trans
        (HigherCat.discrete_app_edge G (toVertex L hL₀ hL₁ (stdSimplex.obj₀Equiv.symm 0)))
  obtain ⟨w, hw₀, hw₁, hwG⟩ := hv g
  obtain ⟨w', hw₀', hw₁', hwG'⟩ := hv g'
  obtain ⟨z, hz₀, hz₁, hzG⟩ := hc g w hw₀ hw₁
  obtain ⟨z', hz₀', hz₁', hzG'⟩ := hc g' w' hw₀' hw₁'
  have hzz : (const z : (Δ[0] : SSet.{max u v}) ⟶ arrows x q) = const z' :=
    CommaNerveCat.hom_ext x q
      ((const_comp _ _).trans ((congrArg const (hz₀.trans hz₀'.symm)).trans (const_comp _ _).symm))
      fun o => by
        rw [InitialVertex.const_app_zero, InitialVertex.const_app_zero, hz₁, hz₁', h]
  have hzz' : z = z' := by
    have e := congrArg (fun f : (Δ[0] : SSet.{max u v}) ⟶ arrows x q =>
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hzz
    simpa only [InitialVertex.const_app_zero] using e
  rw [← hwG, ← hwG', hzG, hzG', hzz']

end Converse

section Universe

variable {κ : Cardinal.{v}} [Fact κ.IsRegular]

attribute [local instance] uliftCategory in
/-- **Compact objects of nerves.**  An object of a category is `κ`-compact in the nerve exactly when
it is `κ`-presentable. -/
theorem isCardinalCompact_nerve_iff_isCardinalPresentable (X : D) :
    SSet.IsCardinalCompact κ (X := nerve D) (nerveEquiv.symm X) ↔ IsCardinalPresentable X κ := by
  refine ⟨fun hX => ⟨fun J _ _ => ⟨fun {F} => ⟨fun {c} hc => ?_⟩⟩⟩,
    fun _ => isCardinalCompact_nerve X⟩
  have hJ := CategoryTheory.IsCardinalFiltered.of_equivalence κ
    (ULift.equivalence.{v, v, u} (C := J))
  have := isFiltered_of_isCardinalFiltered J κ
  let s : Cocone (ULift.equivalence.{v, v, u}.inverse ⋙ F) :=
    c.whisker ULift.equivalence.{v, v, u}.inverse
  have hs : IsColimit s := hc.whiskerEquivalence ULift.equivalence.{v, v, u}.symm
  obtain ⟨c', hc', hx⟩ := exists_coconeCylinder_eq (InfinityCat.nerveCocone s) _
    (InfinityCat.ι₀_nerveCocone s) (InfinityCat.ι₁_nerveCocone s)
  have hcol : SSet.IsColimitCocone c' := by
    rw [isColimitCocone_nerve_iff_infinityCat, hc', hx]
    exact (InfinityCat.isColimitCocone_nerveCocone_iff s).2 ⟨hs⟩
  have hw := hX _ (fun n => small_nerve_obj_of_locallySmall _ n) _ c'
    (isCardinalFiltered_nerve_iff.2 hJ) hcol
  have hq : coconeHomotopy c' = (β_ _ _).hom ≫ InfinityCat.nerveCocone s := by
    rw [coconeHomotopy_eq_braiding_coconeCylinder, hc']
  have h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ coconeHomotopy c' =
      nerveMap (ULift.equivalence.{v, v, u}.inverse ⋙ F) := by
    rw [hq, ← Category.assoc]
    exact (congrArg (· ≫ InfinityCat.nerveCocone s) (CartesianMonoidalCategory.hom_ext _ _
      (by simp) (by simp))).trans (InfinityCat.ι₀_nerveCocone s)
  have h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ coconeHomotopy c' =
      const (nerveEquiv.symm c.pt) := by
    rw [hq, ← Category.assoc]
    exact (congrArg (· ≫ InfinityCat.nerveCocone s) (CartesianMonoidalCategory.hom_ext _ _
      (by simp) (by simp))).trans (InfinityCat.ι₁_nerveCocone s)
  have hα (k : (nerve (ULift.{u} J)) _⦋0⦌) : (coconeHomotopy c').app _
      ((yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v})), (nerve (ULift.{u} J)).σ 0 k) :
        (Δ[1] ⊗ nerve (ULift.{u} J) : SSet.{max u v}) _⦋1⦌) =
          ComposableArrows.mk₁ (c.ι.app (nerveEquiv k).down) := by
    obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective k
    rw [hq]
    exact (InfinityCat.component_eq_app_σ (InfinityCat.nerveHomotopy s.ι) _).symm.trans
      (InfinityCat.component_nerveHomotopy s.ι i)
  refine ⟨Types.FilteredColimit.isColimitOf' _ _ (fun f => ?_) (fun j f g h => ?_)⟩
  · obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
    obtain ⟨k, g, hg⟩ := CommaNerveCat.exists_factor_of_isWeakEquivalence X _ h1
      (nerveEquiv.symm ⟨j⟩) _ h0 (fun k => c.ι.app (nerveEquiv k).down) hα hw f
    exact ⟨(nerveEquiv k).down, g, hg.symm⟩
  · let S := F ⋙ coyoneda.obj (op X)
    have e := eq_of_isWeakEquivalence X _ h1 _ h0 (fun k => c.ι.app (nerveEquiv k).down) hα hw
      (fun k g => ULift.up.{max u v} (colimit.ι S (nerveEquiv k).down g)) (fun {k k'} e g => ?_)
      (k := nerveEquiv.symm ⟨j⟩) (g := f) (g' := g) h
    · exact (Types.FilteredColimit.isColimit_eq_iff' (colimit.isColimit S) f g).1
        (ULift.up_injective e)
    · have h := colimit.w S (j := (nerveEquiv k').down) (j' := (nerveEquiv k).down)
        (nerve.homEquiv e)
      exact congrArg ULift.up ((congrArg (fun m => colimit.ι S (nerveEquiv k').down (g ≫ m))
        (HigherCat.homEquiv_map_nerveMap _ e)).trans (ConcreteCategory.congr_hom h g))

end Universe

end SatakeTheory.IndCompletion
