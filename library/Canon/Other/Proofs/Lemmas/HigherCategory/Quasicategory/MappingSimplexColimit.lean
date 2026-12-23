import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.ExtensionOverSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Simplex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeVertices
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitColumn
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingCylinder

/-!
# Colimits over mapping simplices

For a monotone family of subcomplexes indexed by `T` with a colimit of the diagram on each of its
values, a cocone on the resulting diagram on `T` is a colimit exactly when the composite cocone on
the mapping simplex is: colimits of colimits are colimits. Cocones are transported along the
mapping cylinder of the projection to `T`, which deforms onto `T` and to which cocones extend
from its start simplex by simplex of `T`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {A B T K Y : SSet.{u}} [Quasicategory Y]

omit [Quasicategory Y] in
/-- Restriction along a map preserves and reflects colimit cylinders if it gives a trivial
fibration of cocones. -/
theorem IsColimitCylinder.precomp_iff_of_rlp {k : B ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌}
    (hk : ι₁ ≫ k = const z) (i : A ⟶ B)
    (hi : (MorphismProperty.monomorphisms SSet.{u}).rlp (coconeSpace_o.reindex i (ι₀ ≫ k))) :
    IsColimitCylinder (i ▷ Δ[1] ≫ k) z ↔ IsColimitCylinder k z :=
  IsColimitCylinder.precomp_iff hk i fun H H' h ↦
    (isColimitCocone_congr (η := coconeSpace_o.ofHomotopy H')
      (η' := (coconeSpace_o.reindex i (ι₀ ≫ k)).app _ (coconeSpace_o.ofHomotopy H))
      rfl rfl (by
      change fst _ _ ▷ Δ[1] ≫ H'.h = (i ▷ _) ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ H.h
      rw [h, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        CartesianMonoidalCategory.whiskerRight_fst])).trans
      (isInitialVertex_map_iff_of_rlp hi (coconeSpace_o.ofHomotopy H))

/-- Restriction of cocones to the end of a mapping cylinder is a trivial fibration. -/
theorem mappingCylinder_o.rlp_reindex_top (φ : A ⟶ B) (G : (mappingCylinder_o φ : SSet.{u}) ⟶ Y) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (coconeSpace_o.reindex (top φ) G) :=
  coconeSpace_o.rlp_reindex_of_extension _ G fun n a ↦
    exists_coconeExtension_of_deformation (push φ) _ ∂Δ[n] (ι₀_push φ)
      (unionProd_le_preimage_push φ) G a

namespace mappingSimplex

variable {F : T _⦋0⦌ → K.Subcomplex}

variable (hF : ∀ e : T _⦋1⦌, F (T.δ 1 e) ≤ F (T.δ 0 e))

/-- The projection of the mapping simplex to the index. -/
noncomputable abbrev proj (F : T _⦋0⦌ → K.Subcomplex) : (mappingSimplex F : SSet.{u}) ⟶ T :=
  (mappingSimplex F).ι ≫ fst T K

/-- The first vertex of a simplex. -/
abbrev firstVertex {r : ℕ} (t : T _⦋r⦌) : T _⦋0⦌ :=
  T.map (SimplexCategory.const ⦋0⦌ ⦋r⦌ 0).op t

/-- The cell of the mapping cylinder over a simplex of `T`. -/
noncomputable def cell {r : ℕ} (t : T _⦋r⦌) :
    (Δ[r] : SSet.{u}) ⊗ cone (F (firstVertex t) : SSet.{u}) ⟶
      (mappingCylinder_o (proj F) : SSet.{u}) :=
  Subcomplex.lift (lift (lift (snd _ _) (fst _ _) ≫ cone.pair _ _ ≫
    cone.map (Subcomplex.lift (lift (snd _ _ ≫ yonedaEquiv.symm t)
      (fst _ _ ≫ (F (firstVertex t)).ι)) (by
        rintro m - ⟨⟨x, p⟩, rfl⟩
        exact mem_of_first_map hF t p x.2)))
    (fst _ _ ≫ yonedaEquiv.symm t)) (by
    rintro m - ⟨⟨p, c⟩, rfl⟩ h₀
    rfl)

theorem cell_mem_range_start {r : ℕ} (t : T _⦋r⦌) {l} (p : (Δ[r] : SSet.{u}).obj l)
    (c : (cone (F (firstVertex t) : SSet.{u})).obj l) :
    (cell hF t).app l (p, c) ∈ (Subcomplex.range (mappingCylinder_o.start (proj F))).obj l ↔
      c ∈ (Subcomplex.range (cone.base _)).obj l :=
  (mappingCylinder_o.mem_range_start _).trans (cone.mem_range_base (x := c)).symm

theorem cell_injective {r : ℕ} (t : T _⦋r⦌) {l} (p : (Δ[r] : SSet.{u}).obj l) :
    Function.Injective fun c ↦ (cell hF t).app l (p, c) := by
  intro c c' h
  have h' := (congrArg Prod.fst (congrArg Subtype.val h) :)
  refine ConeSimplex.eq_of (congrArg ConeSimplex.height h' :) fun h₀ h₀' ↦ Subtype.ext ?_
  have key : ∀ {x y : ConeSimplex (mappingSimplex F : SSet.{u}) l}, x = y → ∀ hx hy,
      x.below hx = y.below hy := by
    rintro x _ rfl _ _; rfl
  exact congrArg Prod.snd (congrArg Subtype.val (key h' h₀ h₀'))

/-- Off the boundary the cell is everything over the simplex. -/
theorem exists_cell_eq {r : ℕ} (t : T _⦋r⦌) {l} (p : (Δ[r] : SSet.{u}).obj l)
    (hp : p ∉ (∂Δ[r] : (Δ[r] : SSet.{u}).Subcomplex).obj l)
    (b : (mappingCylinder_o (proj F) : SSet.{u}).obj l)
    (hb : T.map (stdSimplex.objEquiv p).op t = b.1.2) : ∃ c, (cell hF t).app l (p, c) = b := by
  obtain ⟨⟨cb, s⟩, hs⟩ := b
  have hfirst := first_eq_of_notMem_boundary t hp
  have hc : ∀ h₀, (ConeSimplex.below cb h₀).1.2 ∈ (F (firstVertex t)).obj l := fun h₀ ↦ by
    have := (ConeSimplex.below cb h₀).2 0
    rw [show (ConeSimplex.below cb h₀).1.1 = T.map (stdSimplex.objEquiv p).op t from
      (hs h₀).trans hb.symm, hfirst] at this
    exact this
  exact ⟨⟨ConeSimplex.height cb, fun h₀ ↦ ⟨_, hc h₀⟩⟩, Subtype.ext (Prod.ext
    (ConeSimplex.eq_of rfl fun h₀ _ ↦ Subtype.ext (Prod.ext (hb.trans (hs h₀).symm) rfl)) hb)⟩

/-- Cocones extend over a cell when the map restricts to a colimit at its first vertex. -/
theorem extendsCocones_cell (G : (mappingCylinder_o (proj F) : SSet.{u}) ⟶ Y)
    (hG : ∀ t, IsColimitCylinder (fibre F t ▷ Δ[1] ≫ mappingCylinder_o.body _ ≫ G)
      ((mappingCylinder_o.top _ ≫ G).app _ t)) {r : ℕ} (t : T _⦋r⦌) :
    ExtendsCocones ((∂Δ[r] : (Δ[r] : SSet.{u}).Subcomplex).unionProd
      (Subcomplex.range (cone.base (F (firstVertex t) : SSet.{u}))))
        (cell hF t ≫ G) := by
  rw [← Category.id_comp (cell hF t ≫ G), ← id_whiskerRight]
  refine extendsCocones_simplex_of_zero r (𝟙 _) ?_
  intro W W' b k' k'₀ k'₁
  let gv := lift (const ((𝟙 (Δ[r] : SSet.{u}) : _ ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 0)))
    (𝟙 (cone (F (firstVertex t) : SSet.{u}))) ≫ cell hF t ≫ G
  have hgv : IsColimitCylinder (cone.body _ ≫ gv) (gv.app _ (cone.tip _)) := by
    have e₁ : cone.body _ ≫ gv = fibre F (firstVertex t) ▷ Δ[1] ≫
        mappingCylinder_o.body (proj F) ≫ G := by
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, e⟩ ↦ ?_
      refine congrArg (G.app m) (Subtype.ext ?_)
      have hv : ∀ q : (Δ[r] : SSet.{u}).obj m,
          (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[r] : SSet.{u}) ⟶ Δ[r]).app m q =
            stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋r⦌ 0) := fun q ↦ by
        refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ ↦ rfl)))
      have ht : T.map (SimplexCategory.const m.unop ⦋r⦌ 0).op t =
          T.map (SimplexCategory.const m.unop ⦋0⦌ 0).op (firstVertex t) := by
        rw [← T.map_comp_apply]; rfl
      refine Prod.ext (ConeSimplex.eq_of rfl fun _ _ ↦ Subtype.ext (Prod.ext ht rfl)) ht
    have e₂ : gv.app _ (cone.tip _) = (mappingCylinder_o.top (proj F) ≫ G).app _ (firstVertex t) := by
      refine congrArg (G.app _) (Subtype.ext (Prod.ext (ConeSimplex.eq_of rfl fun h _ ↦
        absurd (show (1 : Fin 2) = 0 from h) (by decide)) ?_))
      exact congrArg (fun q ↦ T.map q.op t) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ ↦ rfl)))
    rw [e₁, e₂]
    exact hG _
  have := cone.rlp_reindex_base gv hgv W'.ι (inferInstanceAs (Mono _))
  exact coconeSpace_o.exists_coconeExtension_of_hasLiftingProperty (cone.base _) gv W' b k'
    k'₀ k'₁

include hF in
/-- Maps given over the boundary of a simplex of `T` and on the prescribed part extend over it. -/
theorem exists_cell_extension (G : (mappingCylinder_o (proj F) : SSet.{u}) ⟶ Y)
    (hG : ∀ t, IsColimitCylinder (fibre F t ▷ Δ[1] ≫ mappingCylinder_o.body _ ≫ G)
      ((mappingCylinder_o.top _ ≫ G).app _ t)) {n r : ℕ} (a : Δ[n] ⟶ Y) (t : T _⦋r⦌)
    (g : (overPart
      (fst ((mappingCylinder_o (proj F) : SSet.{u}) ⊗ Δ[n]) Δ[1] ≫ fst _ _ ≫
        (mappingCylinder_o (proj F)).ι ≫ snd _ _)
      (((Subcomplex.range (mappingCylinder_o.start (proj F))).unionProd ∂Δ[n]).unionProd ∂Δ[1])
      t : SSet.{u}) ⟶ Y)
    (hg : ∀ l z, z.1.2.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj l → g.app l z =
      if stdSimplex.asOrderHom z.1.2.2 0 = 0 then G.app l z.1.2.1.1 else a.app l z.1.2.1.2) :
    ∃ g' : (overSimplex (fst ((mappingCylinder_o (proj F) : SSet.{u}) ⊗ Δ[n]) Δ[1] ≫ fst _ _ ≫
        (mappingCylinder_o (proj F)).ι ≫ snd _ _) t : SSet.{u}) ⟶ Y,
      Subcomplex.homOfLE (overPart_le _ _ t) ≫ g' = g := by
  let Q : SSet.{u} := ((mappingCylinder_o (proj F) : SSet.{u}) ⊗ Δ[n]) ⊗ Δ[1]
  let πQ : Q ⟶ T := fst _ _ ≫ fst _ _ ≫ (mappingCylinder_o (proj F)).ι ≫ snd _ _
  let A₀ : Q.Subcomplex :=
    ((Subcomplex.range (mappingCylinder_o.start (proj F))).unionProd ∂Δ[n]).unionProd ∂Δ[1]
  let L : SSet.{u} := F (firstVertex t)
  let B₀ := Subcomplex.range (cone.base L)
  let Ψ : (((Δ[r] : SSet.{u}) ⊗ cone L) ⊗ Δ[n]) ⊗ Δ[1] ⟶ (Δ[r] : SSet.{u}) ⊗ Q :=
    lift (fst _ _ ≫ fst _ _ ≫ fst _ _) ((cell hF t ▷ _) ▷ _)
  let D₁ := ((∂Δ[r] : (Δ[r] : SSet.{u}).Subcomplex).unionProd B₀).unionProd
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
  have hover : ∀ l q, Ψ.app l q ∈ (overSimplex πQ t).obj l := fun l q ↦ rfl
  have hpart : Subcomplex.range (D₁.ι ▷ Δ[1] ≫ Ψ) ≤ overPart πQ A₀ t := by
    rintro l - ⟨⟨⟨⟨⟨p, c⟩, w⟩, hq⟩, e⟩, rfl⟩
    refine ⟨hover l (((p, c), w), e), ?_⟩
    rcases hq with ⟨-, hw⟩ | ⟨⟨-, hc⟩ | ⟨hp, -⟩, -⟩
    exacts [Or.inl ⟨trivial, Or.inr ⟨Or.inl ⟨trivial, hw⟩, trivial⟩⟩,
      Or.inl ⟨trivial, Or.inr ⟨Or.inr ⟨(cell_mem_range_start hF t p c).2 hc, trivial⟩, trivial⟩⟩,
      Or.inr ⟨hp, trivial⟩]
  let k' : (D₁ : SSet.{u}) ⊗ Δ[1] ⟶ Y := Subcomplex.lift _ hpart ≫ g
  have ends : ∀ {l} (q : ((((Δ[r] : SSet.{u}) ⊗ cone L) ⊗ Δ[n]) ⊗ Δ[1]).obj l) (hq)
      (he : q.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj l),
      g.app l ⟨Ψ.app l q, hq⟩ = if stdSimplex.asOrderHom q.2 0 = 0 then
        (cell hF t ≫ G).app l q.1.1 else a.app l q.1.2 := fun {l} q hq he ↦
    hg l ⟨Ψ.app l q, hq⟩ he
  obtain ⟨R, R₀, R₁, Rk⟩ := extendsCocones_cell hF G hG t ∂Δ[n] a k'
    (by
      refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      exact (ends (ι₀.app l z.1) _
        ((mem_boundary_one_iff _).2 (Or.inl fun _ ↦ rfl))).trans (if_pos rfl))
    (by
      refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      exact (ends (ι₁.app l z.1) _
        ((mem_boundary_one_iff _).2 (Or.inr fun _ ↦ rfl))).trans
        (if_neg (show ¬ (1 : Fin 2) = 0 by decide)))
  have hR₀ : ∀ {l} (z : (((Δ[r] : SSet.{u}) ⊗ cone L) ⊗ Δ[n]).obj l)
      {e : (Δ[1] : SSet.{u}).obj l}, (∀ i, stdSimplex.asOrderHom e i = 0) →
      R.app l (z, e) = (cell hF t ≫ G).app l z.1 := fun {l} z {e} he ↦ by
    rw [app_end_zero R z he, R₀]
    rfl
  have hR₁ : ∀ {l} (z : (((Δ[r] : SSet.{u}) ⊗ cone L) ⊗ Δ[n]).obj l)
      {e : (Δ[1] : SSet.{u}).obj l}, (∀ i, stdSimplex.asOrderHom e i = 1) →
      R.app l (z, e) = a.app l z.2 := fun {l} z {e} he ↦ by
    rw [app_end_one R z he, R₁]
    rfl
  have hinj : ∀ l, Function.Injective (Ψ.app l) := by
    rintro l ⟨⟨⟨p, c⟩, w⟩, e⟩ ⟨⟨⟨p', c'⟩, w'⟩, e'⟩ h
    have h' : (p, (((cell hF t).app l (p, c), w), e)) =
        (p', (((cell hF t).app l (p', c'), w'), e')) := h
    obtain ⟨rfl, h₁⟩ := Prod.mk.inj h'
    obtain ⟨h₂, rfl⟩ := Prod.mk.inj h₁
    obtain ⟨h₃, rfl⟩ := Prod.mk.inj h₂
    obtain rfl := cell_injective hF t p h₃
    rfl
  obtain ⟨g', hA', -⟩ := exists_desc_of_cover (overPart_le πQ A₀ t) Ψ hinj hover g R
    (fun l ⟨⟨⟨p, c⟩, w⟩, e⟩ hq ↦ by
      by_cases hz : (((p, c), w) : (((Δ[r] : SSet.{u}) ⊗ cone L) ⊗ Δ[n]).obj l) ∈ D₁.obj l
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app Rk l)
          ((⟨_, hz⟩, e) : ((D₁ : SSet.{u}) ⊗ Δ[1]).obj l)).symm
      · have he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj l := by
          rcases hq.2 with ⟨-, ⟨-, he⟩ | ⟨⟨-, hw⟩ | ⟨hc, -⟩, -⟩⟩ | ⟨hp, -⟩
          exacts [he, absurd (Or.inl ⟨trivial, hw⟩) hz,
            absurd (Or.inr ⟨Or.inl ⟨trivial, (cell_mem_range_start hF t p c).1 hc⟩, trivial⟩) hz,
            absurd (Or.inr ⟨Or.inr ⟨hp, trivial⟩, trivial⟩) hz]
        refine (ends (((p, c), w), e) hq he).trans ?_
        rcases (mem_boundary_one_iff e).1 he with h' | h'
        · exact (if_pos (h' 0)).trans (hR₀ ((p, c), w) h').symm
        · exact (if_neg (show ¬ stdSimplex.asOrderHom e 0 = 0 by rw [h' 0]; decide)).trans
            (hR₁ ((p, c), w) h').symm)
    (by
      rintro l ⟨p, ⟨b, w⟩, e⟩ hz
      by_cases hp : p ∈ (∂Δ[r] : (Δ[r] : SSet.{u}).Subcomplex).obj l
      · exact Or.inl ⟨hz, Or.inr ⟨hp, trivial⟩⟩
      obtain ⟨c, rfl⟩ := exists_cell_eq hF t p hp b hz
      exact Or.inr ⟨(((p, c), w), e), rfl⟩)
  exact ⟨g', SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ hA' l z.1 z.2⟩

include hF in
/-- Restriction of cocones to the start of the mapping cylinder of the projection to `T` is a
trivial fibration when the map restricts to colimits over each vertex. -/
theorem rlp_reindex_start
    (G : (mappingCylinder_o ((mappingSimplex F).ι ≫ fst T K) : SSet.{u}) ⟶ Y)
    (hG : ∀ t, IsColimitCylinder (fibre F t ▷ Δ[1] ≫ mappingCylinder_o.body _ ≫ G)
      ((mappingCylinder_o.top _ ≫ G).app _ t)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (coconeSpace_o.reindex (mappingCylinder_o.start _) G) := by
  let φ : (mappingSimplex F : SSet.{u}) ⟶ T := (mappingSimplex F).ι ≫ fst T K
  let C := Subcomplex.range (mappingCylinder_o.start φ)
  refine coconeSpace_o.rlp_reindex_of_extension _ G fun n a k k₀ k₁ ↦ ?_
  let Q : SSet.{u} := ((mappingCylinder_o φ : SSet.{u}) ⊗ Δ[n]) ⊗ Δ[1]
  let D₀ := C.unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
  let A₀ : Q.Subcomplex := D₀.unionProd ∂Δ[1]
  have hA := Subcomplex.unionProd.isPushout D₀ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have w := coconeEnds_compat D₀ G a k k₀ k₁
  let f : (A₀ : SSet.{u}) ⟶ Y := hA.desc (coconeEnds G a) k w
  have fk : ∀ {m} (z : (D₀ : SSet.{u}).obj m) (e : (Δ[1] : SSet.{u}).obj m) (hz),
      f.app m ⟨(z.1, e), hz⟩ = k.app m (z, e) := fun {m} z e _ ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (hA.inr_desc _ _ w) m)
      ((z, e) : ((D₀ : SSet.{u}) ⊗ Δ[1]).obj m)
  have fe : ∀ {m} (p : Q.obj m) (hp)
      (he : p.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m), f.app m ⟨p, hp⟩ =
        if stdSimplex.asOrderHom p.2 0 = 0 then G.app m p.1.1 else a.app m p.1.2 :=
    fun {m} p _ he ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (hA.inl_desc _ _ w) m)
      ((p.1, ⟨p.2, he⟩) :
        (((mappingCylinder_o φ : SSet.{u}) ⊗ Δ[n]) ⊗ (∂Δ[1] : SSet.{u})).obj m)
  let πQ : Q ⟶ T := fst _ _ ≫ fst _ _ ≫ (mappingCylinder_o φ).ι ≫ snd _ _
  obtain ⟨S, hS⟩ := exists_extension_of_overSimplex πQ f fun {r} t g hg ↦
    exists_cell_extension hF G hG a t g fun l z he ↦
      (hg l z (Or.inl ⟨trivial, he⟩)).trans (fe _ _ he)
  refine ⟨S, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    have he : (ι₀.app m z).2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
      (mem_boundary_one_iff _).2 (Or.inl fun _ ↦ rfl)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hS m)
      ⟨ι₀.app m z, Or.inl ⟨trivial, he⟩⟩).trans ((fe _ _ he).trans (if_pos rfl))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    have he : (ι₁.app m z).2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
      (mem_boundary_one_iff _).2 (Or.inr fun _ ↦ rfl)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hS m)
      ⟨ι₁.app m z, Or.inl ⟨trivial, he⟩⟩).trans
      ((fe _ _ he).trans (if_neg (show ¬ (1 : Fin 2) = 0 by decide)))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, e⟩ ↦ ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hS m)
      ⟨(z.1, e), Or.inr ⟨z.2, trivial⟩⟩).trans (fk z e _)

/-- The values at a pair of positions in the square which collapse to a triangle: the end of the
second interval goes to the last vertex, its start by the first interval to the first two. -/
def cornerValue (x y : Fin 2) : Fin 3 :=
  if y = 1 then 2 else x.castSucc

/-- The collapse of the square onto the triangle. -/
noncomputable def corner : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app m := ↾fun (p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m) ↦ stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun i ↦ cornerValue (stdSimplex.asOrderHom p.1 i) (stdSimplex.asOrderHom p.2 i),
        fun i j hij ↦ by
          have mono : ∀ x x' y y' : Fin 2, x ≤ x' → y ≤ y' →
              cornerValue x y ≤ cornerValue x' y' := by decide
          exact mono _ _ _ _ ((stdSimplex.asOrderHom p.1).monotone hij)
            ((stdSimplex.asOrderHom p.2).monotone hij)⟩)
  naturality _ _ _ := rfl

include hF in
/-- **Colimits of colimits.** Over a monotone family with colimits `g t` of its values, given by
`a`, a cocone `c` on `g` is a colimit exactly when its composite with `a` is one on the mapping
simplex; the composite is given by a filler `Φ` of the two. -/
theorem _root_.SSet.isColimitCylinder_mappingSimplex_iff {g : T ⟶ Y}
    {y : Y _⦋0⦌} (a : (mappingSimplex F : SSet.{u}) ⊗ Δ[1] ⟶ Y)
    (hfib : ∀ t, IsColimitCylinder (fibre F t ▷ Δ[1] ≫ a) (g.app _ t))
    (c : T ⊗ Δ[1] ⟶ Y) (hc₀ : ι₀ ≫ c = g) (hc₁ : ι₁ ≫ c = const y)
    (Φ : (mappingSimplex F : SSet.{u}) ⊗ Δ[2] ⟶ Y) (ha' : _ ◁ stdSimplex.δ 2 ≫ Φ = a)
    (hc' : _ ◁ stdSimplex.δ 0 ≫ Φ = ((mappingSimplex F).ι ≫ fst _ _) ▷ Δ[1] ≫ c) :
    IsColimitCylinder c y ↔
      IsColimitCylinder ((mappingSimplex F : SSet.{u}) ◁ stdSimplex.δ 1 ≫ Φ) y := by
  let φ : (mappingSimplex F : SSet.{u}) ⟶ T := (mappingSimplex F).ι ≫ fst T K
  let a₂ : ((mappingSimplex F : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ corner) ≫ Φ
  have cornerEq : ∀ {m} (h e : (Δ[1] : SSet.{u}).obj m) (i : Fin 3),
      (∀ l, cornerValue (stdSimplex.asOrderHom h l) (stdSimplex.asOrderHom e l) =
        Fin.succAbove i (if i = 2 then stdSimplex.asOrderHom h l
          else stdSimplex.asOrderHom e l)) →
      corner.app m (h, e) = (stdSimplex.δ i).app m (if i = 2 then h else e) := by
    intro m h e i hi
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun l ↦ (hi l).trans ?_)))
    split_ifs <;> rfl
  have h₂ : ι₁ ▷ Δ[1] ≫ a₂ = φ ▷ Δ[1] ≫ c := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, e⟩ ↦ ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hc' m)
      ((x, e) : ((mappingSimplex F : SSet.{u}) ⊗ Δ[1]).obj m))
    refine congrArg (fun z ↦ Φ.app m (x, z)) (cornerEq _ e 0 fun l ↦ ?_)
    change cornerValue 1 _ = Fin.succAbove 0 (stdSimplex.asOrderHom e l)
    generalize stdSimplex.asOrderHom e l = z
    fin_cases z <;> rfl
  let ξ := mappingCylinder_o.desc a₂ c h₂
  have hbody : mappingCylinder_o.body φ ▷ Δ[1] ≫ ξ = a₂ := mappingCylinder_o.body_desc a₂ c h₂
  have htop : mappingCylinder_o.top φ ▷ Δ[1] ≫ ξ = c := mappingCylinder_o.top_desc a₂ c h₂
  have hξ : ι₁ ≫ ξ = const y := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    have hy : ∀ s, c.app m (ι₁.app m s) = (const y : T ⟶ Y).app m s :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hc₁ m)
    by_cases h : stdSimplex.asOrderHom (ConeSimplex.height x.1.1) 0 = 0
    · refine (dif_pos h).trans ?_
      refine Eq.trans ?_ (((ConcreteCategory.congr_hom (NatTrans.congr_app hc' m)
        (ι₁.app m (ConeSimplex.below x.1.1 h))).trans (hy _)).trans rfl)
      refine congrArg (fun z ↦ Φ.app m (_, z)) ((cornerEq _ _ 0 fun l ↦ ?_).trans rfl)
      change cornerValue _ 1 = Fin.succAbove 0 1
      generalize stdSimplex.asOrderHom (ConeSimplex.height x.1.1) l = z
      fin_cases z <;> rfl
    · exact (dif_neg h).trans (hy x.1.2)
  let G := ι₀ ≫ ξ
  have hG₁ : mappingCylinder_o.body φ ≫ G = a := by
    rw [← ι₀_comp_assoc, hbody, ← ha']
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, h⟩ ↦ ?_
    refine congrArg (fun z ↦ Φ.app m (x, z)) ((cornerEq h _ 2 fun l ↦ ?_).trans (if_pos rfl ▸ rfl))
    change cornerValue _ 0 = Fin.succAbove 2 (stdSimplex.asOrderHom h l)
    generalize stdSimplex.asOrderHom h l = z
    fin_cases z <;> rfl
  have hG₂ : mappingCylinder_o.top φ ≫ G = g := by rw [← ι₀_comp_assoc, htop, hc₀]
  have hb : mappingCylinder_o.start φ ▷ Δ[1] ≫ ξ =
      (mappingSimplex F : SSet.{u}) ◁ stdSimplex.δ 1 ≫ Φ := by
    rw [mappingCylinder_o.start_eq, comp_whiskerRight_assoc, hbody]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, e⟩ ↦ ?_
    refine congrArg (fun z ↦ Φ.app m (x, z)) (cornerEq _ e 1 fun l ↦ ?_)
    change cornerValue 0 _ = Fin.succAbove 1 (stdSimplex.asOrderHom e l)
    generalize stdSimplex.asOrderHom e l = z
    fin_cases z <;> rfl
  rw [← htop, ← hb, IsColimitCylinder.precomp_iff_of_rlp hξ _
      (mappingCylinder_o.rlp_reindex_top φ G),
    IsColimitCylinder.precomp_iff_of_rlp hξ _
      (rlp_reindex_start hF G fun t ↦ by rw [hG₁, hG₂]; exact hfib t)]

end mappingSimplex

end SSet
