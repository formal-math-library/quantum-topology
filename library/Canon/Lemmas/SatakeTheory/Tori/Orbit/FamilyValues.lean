import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.InfinityCat.PullbackFibreHo
import Canon.Lemmas.SatakeTheory.Existence.DiscreteFamily
import Canon.Lemmas.SatakeTheory.Tori.Orbit.TerminalEnd

/-!
# The values of families of sections

Families of coCartesian sections over the nerve of a category have values in the fibres.  In the
homotopy category, transport along an arrow carries the values at its source to those at its target,
up to a natural isomorphism that is given by the sections.  If the mapping spaces between the values
of two sections are discrete in the fibres, then they are so in the total space.

See more: Lurie, *Higher topos theory*, Section 2.4.2.

## Main definitions and results

* `SatakeTheory.memberSection`: the sections of a family.
* `SatakeTheory.exists_iso_values`: transport of the values.
* `SatakeTheory.exists_family_baseChange`: the same for a family over a functor.
* `SatakeTheory.exists_filler_mapSpace_of_section`: discrete mapping spaces.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp homotopyHo)
open InfinityCat.MapEdge (component)

noncomputable section

namespace SatakeTheory

variable {O B : Type w} [Category.{0} O] [Category.{0} B] {R S N K D : SSet.{w}} {r : R ⟶ nerve O}
  {m : B ⥤ O} {p : D ⟶ R} {q : D ⟶ nerve B}

/-- A homotopy with coCartesian components over an arrow is a natural strongly cocartesian arrow of
the homotopy category. -/
theorem exists_natTrans_of_coCartesianHomotopy [Quasicategory D] {b b' : B} {f : b ⟶ b'}
    {H : K ⊗ Δ[1] ⟶ D} (hH : IsCoCartesianTransformation q (nerve.edgeMk f).edge H)
    {F G : ((truncation 2).obj K).HomotopyCategory ⥤ ((truncation 2).obj D).HomotopyCategory}
    (hF : F = mapHo (ι₀ ≫ H)) (hG : G = mapHo (ι₁ ≫ H)) :
    ∃ σ : F ⟶ G, (∀ c, (indexFunctor q).IsStronglyCocartesian f (σ.app c)) ∧
      ∀ k, Arrow.mk (σ.app (HomotopyCategory.mk k)) =
        Arrow.mk (HomotopyCategory.homMk (component H rfl rfl k).toTruncated) := by
  subst hF hG
  refine ⟨homotopyHo H rfl rfl, fun c => ?_, fun k => rfl⟩
  obtain ⟨k, rfl⟩ := HomotopyCategory.mk_surjective c
  exact IsCoCartesianEdge.isStronglyCocartesian_homMk (e := component H rfl rfl k) (hH.2 k) f
    ((SSet.yonedaEquiv_comp _ _).symm.trans (by
      rw [Category.assoc, hH.1]
      exact component_snd_yonedaEquiv_symm _ k))

section Family

/-- The section at an object of a family of sections. -/
abbrev memberSection (E : nerve B ⊗ N ⟶ D) (x : N _⦋0⦌) : nerve B ⟶ D :=
  lift (𝟙 _) (SSet.const x) ≫ E

/-- The arrows of a family of sections over an arrow of the base. -/
abbrev valueArrow (E : nerve B ⊗ N ⟶ D) {b b' : B} (f : b ⟶ b') : N ⊗ Δ[1] ⟶ D :=
  lift (constEdge N (nerve.edgeMk f)) (fst _ _) ≫ E

variable {E : nerve B ⊗ N ⟶ D} (hE : E ≫ q = fst _ _)
  (hEc : ∀ x e, IsCoCartesianEdge q ((memberSection E x).app _ e)) {b b' : B} (f : b ⟶ b')

theorem memberSection_app_vertex {s : (nerve B) _⦋0⦌} {u : N ⟶ D}
    (h : u = lift (SSet.const s) (𝟙 N) ≫ E) (x : N _⦋0⦌) :
    u.app _ x = (memberSection E x).app _ s := by
  subst h
  exact (congrArg (fun z => E.app _ (z, x)) (SSet.const_app_vertex s x)).trans
    (congrArg (fun z => E.app _ (s, z)) (SSet.const_app_vertex x s)).symm

theorem component_valueArrow (x : N _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ valueArrow E f) =
      (memberSection E x).app _ (nerve.edgeMk f).edge := by
  have h : lift (SSet.const x) (𝟙 Δ[1]) ≫ valueArrow E f =
      SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ≫ memberSection E x := by
    simp only [← Category.assoc]
    refine congrArg (· ≫ E) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [constEdge]
  rw [h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

include hE hEc in
theorem isCoCartesianTransformation_valueArrow :
    IsCoCartesianTransformation q (nerve.edgeMk f).edge (valueArrow E f) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [Category.assoc, hE, lift_fst]
    rfl
  · rw [component_valueArrow]
    exact hEc _ _

include hE hEc in
/-- **Transport of the values of a family of coCartesian sections.**  Here `v` and `v'` are the
values at the source and at the target of `f`, and `τ` is transport along `f`. -/
theorem exists_iso_values [Quasicategory D] {C C' : SSet.{w}} {j : C ⟶ D} {j' : C' ⟶ D}
    (hj' : (indexFunctor q).IsFibreModel b' (mapHo j')) {T : C ⟶ C'}
    {τ : mapHo j ⟶ mapHo T ⋙ mapHo j'}
    (hτ : ∀ c, (indexFunctor q).IsStronglyCocartesian f (τ.app c)) {v : N ⟶ C} {v' : N ⟶ C'}
    (hv : v ≫ j = lift (SSet.const (nerveEquiv.symm b)) (𝟙 _) ≫ E)
    (hv' : v' ≫ j' = lift (SSet.const (nerveEquiv.symm b')) (𝟙 _) ≫ E) :
    ∃ θ : mapHo v ⋙ mapHo T ≅ mapHo v', ∀ x,
      Arrow.mk (τ.app ((mapHo v).obj (HomotopyCategory.mk x)) ≫
        (mapHo j').map (θ.hom.app (HomotopyCategory.mk x))) =
          Arrow.mk ((nerveHoFunctor (memberSection E x)).map f) := by
  have h₀ : ι₀ ≫ valueArrow E f = v ≫ j := by
    rw [hv, comp_lift_assoc, ι₀_fst]
    exact congrArg (fun φ => lift φ (𝟙 N) ≫ E) (ι₀_constEdge _)
  have h₁ : ι₁ ≫ valueArrow E f = v' ≫ j' := by
    rw [hv', comp_lift_assoc, ι₁_fst]
    exact congrArg (fun φ => lift φ (𝟙 N) ≫ E) (ι₁_constEdge _)
  obtain ⟨σ, hσ, hσ'⟩ := exists_natTrans_of_coCartesianHomotopy
    (isCoCartesianTransformation_valueArrow hE hEc f) (F := mapHo v ⋙ mapHo j)
    (G := mapHo v' ⋙ mapHo j') (by rw [h₀, mapHo_comp]) (by rw [h₁, mapHo_comp])
  obtain ⟨θ, hθ⟩ := exists_iso_of_transformations hj' (A := mapHo v ⋙ mapHo T)
    (Functor.whiskerLeft (mapHo v) τ) σ (fun c => hτ _) hσ
  exact ⟨θ, fun x => (congrArg Arrow.mk (hθ (HomotopyCategory.mk x))).trans
    ((hσ' x).trans (HomotopyCategory.congr_arrowMk_homMk _ _ (component_valueArrow f x)))⟩

end Family

section BaseChange

variable (sq : IsPullback p q r (nerveMap m))

include sq

/-- The fibres of a base change are those of the family. -/
theorem exists_fibre_baseChange (b : B) :
    ∃ e : (fibre r (nerveEquiv.symm (m.obj b)) : SSet.{w}) ≅ fibre q (nerveEquiv.symm b),
      (e.hom ≫ (fibre q _).ι) ≫ p = (fibre r _).ι ∧
        (e.hom ≫ (fibre q _).ι) ≫ q = SSet.const (nerveEquiv.symm b) := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq (s := nerveEquiv.symm b)
    (v := nerveEquiv.symm (m.obj b)) (ComposableArrows.ext₀ rfl)
  refine ⟨e.symm, ?_, (Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·)
    (fibre_ι_comp q _)).trans (comp_const _ _))⟩
  rw [Category.assoc, ← he]
  exact e.inv_hom_id_assoc _

/-- Transport between the fibres of a family, in a base change. -/
theorem exists_natTrans_of_isAssociatedFunctor [Quasicategory D] {b b' : B} {f : b ⟶ b'}
    {T : (fibre r (nerveEquiv.symm (m.obj b)) : SSet.{w}) ⟶ fibre r (nerveEquiv.symm (m.obj b'))}
    (hT : IsAssociatedFunctor r (nerve.edgeMk (m.map f)) T)
    {j : (fibre r (nerveEquiv.symm (m.obj b)) : SSet.{w}) ⟶ D} (hjp : j ≫ p = (fibre r _).ι)
    (hjq : j ≫ q = SSet.const (nerveEquiv.symm b))
    {j' : (fibre r (nerveEquiv.symm (m.obj b')) : SSet.{w}) ⟶ D} (hjp' : j' ≫ p = (fibre r _).ι)
    (hjq' : j' ≫ q = SSet.const (nerveEquiv.symm b')) :
    ∃ τ : mapHo j ⟶ mapHo T ⋙ mapHo j',
      ∀ c, (indexFunctor q).IsStronglyCocartesian f (τ.app c) := by
  obtain ⟨g, ⟨hg, hgc⟩, hg₀, hg₁⟩ := hT
  have e : (nerveMap m).app _ (nerve.edgeMk f).edge = (nerve.edgeMk (m.map f)).edge :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h : g ≫ r = constEdge _ (nerve.edgeMk f) ≫ nerveMap m :=
    hg.trans (((Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·)
      ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ e)))).symm)
  have h₀ : ι₀ ≫ sq.lift g _ h = j := sq.hom_ext (by rw [Category.assoc, sq.lift_fst, hg₀, hjp])
    (by rw [Category.assoc, sq.lift_snd, hjq]; exact ι₀_constEdge _)
  have h₁ : ι₁ ≫ sq.lift g _ h = T ≫ j' := sq.hom_ext
    (by rw [Category.assoc, sq.lift_fst, hg₁, Category.assoc, hjp'])
    (by rw [Category.assoc, sq.lift_snd, Category.assoc, hjq']
        exact (ι₁_constEdge _).trans (comp_const _ _).symm)
  obtain ⟨τ, hτ, -⟩ := exists_natTrans_of_coCartesianHomotopy (H := sq.lift g _ h) (F := mapHo j)
    (G := mapHo T ⋙ mapHo j') ⟨sq.lift_snd _ _ _, fun k => .of_isPullback sq (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_fst]
      exact hgc k)⟩ (by rw [h₀]) (by rw [h₁, mapHo_comp])
  exact ⟨τ, hτ⟩

/-- **The values of a family of coCartesian sections over a functor** `m`, in the base change along
`m`: their transports to the fibre over `t` are its values there. -/
theorem exists_family_baseChange [Quasicategory D] {ev : nerve B ⊗ S ⟶ R} {a : N ⟶ S}
    (hev : ev ≫ r = fst _ _ ≫ nerveMap m) (ha : ∀ x {b b' : B} (f : b ⟶ b'),
      IsCoCartesianEdge r (ev.app _ ((nerve.edgeMk f).edge, S.σ 0 (a.app _ x))))
    {j : ∀ b, (fibre r (nerveEquiv.symm (m.obj b)) : SSet.{w}) ⟶ D}
    (hjp : ∀ b, j b ≫ p = (fibre r _).ι) (hjq : ∀ b, j b ≫ q = SSet.const (nerveEquiv.symm b))
    {t : B} (hjt : (indexFunctor q).IsFibreModel t (mapHo (j t))) {f : ∀ b, b ⟶ t}
    {T : ∀ b, (fibre r (nerveEquiv.symm (m.obj b)) : SSet.{w}) ⟶
      fibre r (nerveEquiv.symm (m.obj t))} {τ : ∀ b, mapHo (j b) ⟶ mapHo (T b) ⋙ mapHo (j t)}
    (hτ : ∀ b c, (indexFunctor q).IsStronglyCocartesian (f b) ((τ b).app c))
    {v : ∀ b, N ⟶ (fibre r (nerveEquiv.symm (m.obj b)) : SSet.{w})}
    (hv : ∀ b, v b ≫ (fibre r _).ι = lift (SSet.const (nerveEquiv.symm b)) a ≫ ev) :
    ∃ E : nerve B ⊗ N ⟶ D, E ≫ p = nerve B ◁ a ≫ ev ∧ E ≫ q = fst _ _ ∧
      (∀ x e, IsCoCartesianEdge q ((memberSection E x).app _ e)) ∧
      (∀ b, v b ≫ j b = lift (SSet.const (nerveEquiv.symm b)) (𝟙 _) ≫ E) ∧
      ∃ θ : ∀ b, mapHo (v b) ⋙ mapHo (T b) ≅ mapHo (v t), ∀ b x,
        Arrow.mk ((τ b).app ((mapHo (v b)).obj (HomotopyCategory.mk x)) ≫
          (mapHo (j t)).map ((θ b).hom.app (HomotopyCategory.mk x))) =
            Arrow.mk ((nerveHoFunctor (memberSection E x)).map (f b)) := by
  have h : (nerve B ◁ a ≫ ev) ≫ r = fst _ _ ≫ nerveMap m := by
    rw [Category.assoc, hev, whiskerLeft_fst_assoc]
  have hc (x e) : IsCoCartesianEdge q ((memberSection (sq.lift _ _ h) x).app _ e) := by
    refine .of_isPullback sq ?_
    obtain ⟨b, b', f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have h' : (memberSection (sq.lift _ _ h) x ≫ p).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        ev.app _ ((nerve.edgeMk f).edge, S.σ 0 (a.app _ x)) := by
      rw [Category.assoc, sq.lift_fst]
      refine congrArg (fun z => ev.app _ ((nerve.edgeMk f).edge, z)) ?_
      refine (NatTrans.naturality_apply a _ x).trans ?_
      exact congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => S.map ψ.op (a.app _ x))
        (SimplexCategory.eq_const_to_zero _).symm
    exact (congrArg (IsCoCartesianEdge r) h').mpr (ha x f)
  have hvj (b : B) : v b ≫ j b = lift (SSet.const (nerveEquiv.symm b)) (𝟙 _) ≫ sq.lift _ _ h := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, hjp, hv, Category.assoc, sq.lift_fst, lift_whiskerLeft_assoc,
        Category.id_comp]
    · rw [Category.assoc, hjq, Category.assoc, sq.lift_snd, lift_fst]
      exact comp_const _ _
  choose θ hθ using fun b =>
    exists_iso_values (sq.lift_snd _ _ h) hc (f b) hjt (hτ b) (hvj b) (hvj t)
  exact ⟨sq.lift _ _ h, sq.lift_fst _ _ _, sq.lift_snd _ _ _, hc, hvj, θ, hθ⟩

end BaseChange

/-- An isomorphism with a fibre is a fibre of the homotopy category. -/
theorem isFibreModel_mapHo [InnerFibration q] {b : B}
    (e : K ≅ (fibre q (nerveEquiv.symm b) : SSet.{w})) :
    (indexFunctor q).IsFibreModel b (mapHo (e.hom ≫ (fibre q _).ι)) := by
  have h {X Y : SSet.{w}} (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X) :
      mapHo f ⋙ mapHo g = 𝟭 _ := by
    rw [← mapHo_comp, h]
    exact HomotopyCategory.functor_ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [mapHo_comp]
  exact (isFibreModel_fibreHo (p := q) b).comp_iso (mapHo e.hom) (mapHo e.inv)
    (h _ _ e.hom_inv_id) (h _ _ e.inv_hom_id)

/-- Isomorphisms keep fillers in mapping spaces. -/
theorem exists_filler_mapSpace_app (e : K ⟶ D) [IsIso e] {x y : K _⦋0⦌} {n : ℕ}
    (h : ∀ β : (∂Δ[n] : SSet.{w}) ⟶ K.mapSpace x y, ∃ σ : Δ[n] ⟶ K.mapSpace x y, ∂Δ[n].ι ≫ σ = β)
    (β : (∂Δ[n] : SSet.{w}) ⟶ D.mapSpace (e.app _ x) (e.app _ y)) :
    ∃ σ : Δ[n] ⟶ D.mapSpace (e.app _ x) (e.app _ y), ∂Δ[n].ι ≫ σ = β := by
  have : IsIso (mapSpaceMap e x y) := by
    unfold mapSpaceMap
    exact pullback.map_isIso _ _ _ _ _ _ _ _ _
  obtain ⟨σ, hσ⟩ := h (β ≫ inv (mapSpaceMap e x y))
  exact ⟨σ ≫ mapSpaceMap e x y, by
    rw [← Category.assoc, hσ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

/-- **Discrete mapping spaces between the values of two sections** `σ` and `σ'`, from those of a
fibre. -/
theorem exists_filler_mapSpace_of_section (hq : IsCoCartesianFibration q) {σ σ' : nerve B ⟶ D}
    (hσ : σ ≫ q = 𝟙 _) (hσc : ∀ e, IsCoCartesianEdge q (σ.app _ e)) {s : (nerve B) _⦋0⦌}
    {z y : (fibre q s : SSet.{w}) _⦋0⦌} (hz : z.1 = σ.app _ s) (hy : y.1 = σ'.app _ s)
    (h : ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{w}) ⟶ (fibre q s : SSet.{w}).mapSpace z y),
      ∃ τ : Δ[n + 2] ⟶ (fibre q s : SSet.{w}).mapSpace z y, ∂Δ[n + 2].ι ≫ τ = β)
    (x : (nerve B) _⦋0⦌) (n : ℕ)
    (β : (∂Δ[n + 2] : SSet.{w}) ⟶ D.mapSpace (σ.app _ x) (σ'.app _ s)) :
    ∃ τ : Δ[n + 2] ⟶ D.mapSpace (σ.app _ x) (σ'.app _ s), ∂Δ[n + 2].ι ≫ τ = β := by
  have hs {n : ℕ} (x : (nerve B) _⦋n⦌) : q.app _ (σ.app _ x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) x
  revert β
  rw [← hy]
  refine exists_filler_mapSpace_of_fibre hq y (fun m => ⟨z, Edge.mk (σ.app _ m.edge) ?_ ?_, hs _,
    hσc _, h⟩) n
  · rw [← δ_naturality_apply, m.src_eq, hs]
  · rw [← δ_naturality_apply, m.tgt_eq, hz]

end SatakeTheory
