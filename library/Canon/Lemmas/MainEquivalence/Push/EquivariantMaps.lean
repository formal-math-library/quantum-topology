import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Induced
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.InducedExists

/-!
# Torsors induced along a cocycle

Let `E` be a torsor under `G` and `κ` a map from `E × G` to `G'` with
`κ (x, g h) = κ (x, g) κ (x g, h)`.  There is a torsor `T` under `G'` with a map `t` from `E` such
that `t (x g) = t (x) κ (x, g)`, and other maps of this kind factor through it.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_equivariant`: the torsor exists.
* `AlgebraicGeometry.SchemeTorsor.existsUnique_mapOver_of_equivariant`: it is universal.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

open SieveDescent

variable {B : Scheme.{u}} {G G' Y Y' : Over B} [GrpObj G] [GrpObj G']

/-- **Maps out of the torsor induced along a cocycle.** -/
theorem existsUnique_desc_of_equivariant {E : SchemeTorsor G Y'} {T : SchemeTorsor G' Y'}
    {F : SchemeTorsor G' Y} {q : Y' ⟶ Y} {κ : E.tot ⊗ G ⟶ G'} {t : E.tot ⟶ T.tot}
    (ht_proj : t ≫ T.proj = E.proj) (ht : E.act ≫ t = lift (fst E.tot G ≫ t) κ ≫ T.act)
    {h : E.tot ⟶ F.tot} (h_proj : h ≫ F.proj = E.proj ≫ q)
    (hh : E.act ≫ h = lift (fst E.tot G ≫ h) κ ≫ F.act) :
    ∃! θ : T.tot ⟶ F.tot, t ≫ θ = h ∧ θ ≫ F.proj = T.proj ≫ q ∧
      T.act ≫ θ = lift (fst T.tot G' ≫ θ) (snd T.tot G') ≫ F.act := by
  let e := E.pullbackFst T.proj
  let s := (E.pullback T.proj).proj
  have hes : (e ≫ t) ≫ T.proj = s ≫ T.proj := by
    rw [Category.assoc, ht_proj]
    exact E.pullbackFst_proj T.proj
  obtain ⟨g, hg, -⟩ := T.existsUnique_translation (e ≫ t) s hes
  obtain ⟨θ, hθ, -⟩ := (E.pullback T.proj).existsUnique_desc (lift (e ≫ h) g ≫ F.act) (by
    let a := fst (E.pullback T.proj).tot G ≫ e
    let β := snd (E.pullback T.proj).tot G
    let g₁ := (E.pullback T.proj).act ≫ g
    have ha : (E.pullback T.proj).act ≫ e = lift a β ≫ E.act := E.act_pullbackFst T.proj
    have hg₁ : (lift a β ≫ κ) * g₁ = fst (E.pullback T.proj).tot G ≫ g := by
      refine (T.existsUnique_translation (a ≫ t) (fst (E.pullback T.proj).tot G ≫ s)
        (by simp only [a, Category.assoc, ← hes])).unique ?_ ?_
      · refine (T.action.act_mul _ _ _).trans (Eq.trans ?_ (E.pullback T.proj).act_proj)
        have e₁ := (E.pullback T.proj).act ≫= hg
        rw [comp_lift_assoc, reassoc_of% ha, ht, comp_lift_assoc, lift_fst_assoc] at e₁
        exact e₁
      · have e₁ := fst (E.pullback T.proj).tot G ≫= hg
        rw [comp_lift_assoc] at e₁
        simpa [a] using e₁
    rw [comp_lift_assoc, comp_lift_assoc, reassoc_of% ha, hh, comp_lift_assoc, lift_fst_assoc]
    change lift (lift (a ≫ h) (lift a β ≫ κ) ≫ F.act) g₁ ≫ F.act = _
    rw [← F.action.act_mul, hg₁]
    simp only [a, Category.assoc])
  -- the value at a point translated from the image of `E`
  have key : ∀ {V : Over B} (y : V ⟶ E.tot) (x : V ⟶ T.tot) (γ : V ⟶ G'),
      lift (y ≫ t) γ ≫ T.act = x → x ≫ θ = lift (y ≫ h) γ ≫ F.act := by
    intro V y x γ hx
    have hw : y ≫ E.proj = x ≫ T.proj := by
      rw [← hx, Category.assoc, T.act_proj, lift_fst_assoc, Category.assoc, ht_proj]
    let j := (E.isPullback_pullbackFst T.proj).lift y x hw
    have hje : j ≫ e = y := IsPullback.lift_fst _ _ _ _
    have hjs : j ≫ s = x := IsPullback.lift_snd _ _ _ _
    have hjg : j ≫ g = γ := by
      refine (T.existsUnique_translation (y ≫ t) x ?_).unique ?_ hx
      · rw [Category.assoc, ht_proj, hw]
      · rw [← hjs, ← hg, comp_lift_assoc, reassoc_of% hje]
    rw [← hjs, Category.assoc, hθ, comp_lift_assoc, reassoc_of% hje, hjg]
  refine ⟨θ, ⟨?_, ?_, ?_⟩, fun θ' ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  · refine (key (𝟙 _) t 1 ?_).trans ?_
    · rw [Category.id_comp]; exact T.action.act_one_point t
    · rw [Category.id_comp]; exact F.action.act_one_point h
  · refine (E.pullback T.proj).cancel_proj ?_
    rw [reassoc_of% hθ, F.act_proj, lift_fst_assoc, Category.assoc, h_proj]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q)
      (E.pullbackFst_proj T.proj)).trans (Category.assoc _ _ _))
  · refine (E.pullback (fst T.tot G' ≫ T.proj)).cancel_proj ?_
    let p := (E.pullback (fst T.tot G' ≫ T.proj)).proj
    let y := E.pullbackFst (fst T.tot G' ≫ T.proj)
    have hy : (y ≫ t) ≫ T.proj = (p ≫ fst T.tot G') ≫ T.proj := by
      rw [Category.assoc, ht_proj, Category.assoc]
      exact E.pullbackFst_proj _
    obtain ⟨γ, hγ, -⟩ := T.existsUnique_translation (y ≫ t) (p ≫ fst T.tot G') hy
    have h₁ := key y (p ≫ T.act) (γ * (p ≫ snd T.tot G')) (by
      rw [T.action.act_mul, hγ, ← comp_lift_assoc, lift_fst_snd, Category.id_comp])
    have h₂ := key y (p ≫ fst T.tot G') γ hγ
    change p ≫ T.act ≫ θ = p ≫ lift _ _ ≫ F.act
    rw [← Category.assoc, h₁, F.action.act_mul, ← h₂, comp_lift_assoc, Category.assoc]
  · refine (E.pullback T.proj).cancel_proj ?_
    rw [hθ]
    conv_lhs => rw [show (E.pullback T.proj).proj = s from rfl, ← hg, Category.assoc, h₃,
      comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, h₁]

/-- **Maps out of the torsor induced along a cocycle**, as maps of torsors. -/
theorem existsUnique_mapOver_of_equivariant {E : SchemeTorsor G Y'} {T : SchemeTorsor G' Y'}
    {F : SchemeTorsor G' Y} {q : Y' ⟶ Y} {κ : E.tot ⊗ G ⟶ G'} {t : E.tot ⟶ T.tot}
    (ht_proj : t ≫ T.proj = E.proj) (ht : E.act ≫ t = lift (fst E.tot G ≫ t) κ ≫ T.act)
    {h : E.tot ⟶ F.tot} (h_proj : h ≫ F.proj = E.proj ≫ q)
    (hh : E.act ≫ h = lift (fst E.tot G ≫ h) κ ≫ F.act) :
    ∃! m : MapOver q T F, t ≫ m.hom = h := by
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, hu⟩ := existsUnique_desc_of_equivariant ht_proj ht h_proj hh
  exact ⟨⟨θ, isPullback_of_equivariant θ h₂ h₃, h₃⟩, h₁, fun m hm =>
    MapOver.ext (hu _ ⟨hm, m.isPullback.w, m.act_hom⟩)⟩

variable [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]

/-- **The torsor induced along a cocycle exists.** -/
theorem exists_equivariant (E : SchemeTorsor G Y) {κ : E.tot ⊗ G ⟶ G'}
    (hκ : ∀ {V : Over B} (x : V ⟶ E.tot) (g h : V ⟶ G),
      lift x (g * h) ≫ κ = (lift x g ≫ κ) * (lift (lift x g ≫ E.act) h ≫ κ)) :
    ∃ (T : SchemeTorsor G' Y) (t : E.tot ⟶ T.tot), t ≫ T.proj = E.proj ∧
      E.act ≫ t = lift (fst E.tot G ≫ t) κ ≫ T.act := by
  have := E.flat
  have := E.surjective
  have := E.locallyOfFinitePresentation
  let R : Sieve Y.left := Sieve.generate (Presieve.singleton E.proj.left)
  have hR : R ∈ Scheme.fppfTopology Y.left := Precoverage.generate_mem_toGrothendieck
    (Scheme.Hom.singleton_mem_fppfPrecoverage E.proj.left)
  -- every member has a section of `E`
  have hs : ∀ i : R.arrows.category, ∃ s : member i ⟶ E.tot, s ≫ E.proj = memberι i := by
    intro i
    obtain ⟨W, h, g, hg', hg⟩ := i.property
    obtain ⟨⟩ := hg'
    exact ⟨Over.homMk h (by
      rw [← Over.w E.proj, ← Category.assoc]
      exact congrArg (· ≫ _) hg), Over.OverMorphism.ext hg⟩
  choose s hs using hs
  -- transition elements
  have hc : ∀ {i j : R.arrows.category} (a : i ⟶ j),
      ∃! c : member i ⟶ G, lift (memberMap a ≫ s j) c ≫ E.act = s i := fun {i j} a =>
    E.existsUnique_translation _ _ (by rw [Category.assoc, hs, memberMap_memberι, hs])
  choose c hc' using fun {i j : R.arrows.category} (a : i ⟶ j) => (hc a).exists
  have hm : ∀ {i j l : R.arrows.category} (a : i ⟶ j) (b : j ⟶ l),
      memberMap (a ≫ b) = memberMap a ≫ memberMap b := fun a b => Over.OverMorphism.ext rfl
  have hm1 : ∀ i : R.arrows.category, memberMap (𝟙 i) = 𝟙 (member i) := fun i =>
    Over.OverMorphism.ext rfl
  have hc1 : ∀ i : R.arrows.category, c (𝟙 i) = 1 := fun i =>
    (hc (𝟙 i)).unique (hc' _) (by rw [hm1, Category.id_comp]; exact E.action.act_one_point _)
  have hc2 : ∀ {i j l : R.arrows.category} (a : i ⟶ j) (b : j ⟶ l),
      c (a ≫ b) = (memberMap a ≫ c b) * c a := fun {i j l} a b =>
    (hc (a ≫ b)).unique (hc' _) (by
      change lift _ _ ≫ E.action.act = _
      rw [E.action.act_mul, hm, Category.assoc, ← comp_lift, Category.assoc,
        show lift (memberMap b ≫ s l) (c b) ≫ E.action.act = s j from hc' b]
      exact hc' a)
  -- their images
  have κ_one {V : Over B} (x : V ⟶ E.tot) : lift x 1 ≫ κ = 1 := by
    have h := hκ x 1 1
    rw [mul_one, show lift x 1 ≫ E.act = x from E.action.act_one_point x] at h
    exact mul_eq_left.1 h.symm
  let γ {i j : R.arrows.category} (a : i ⟶ j) : member i ⟶ G' := lift (memberMap a ≫ s j) (c a) ≫ κ
  have γ_one (i : R.arrows.category) : γ (𝟙 i) = 1 := by
    dsimp only [γ]
    rw [hc1, κ_one]
  have γ_comp {i j l : R.arrows.category} (a : i ⟶ j) (b : j ⟶ l) :
      γ (a ≫ b) = (memberMap a ≫ γ b) * γ a := by
    dsimp only [γ]
    rw [hc2, hκ, hm, Category.assoc, ← comp_lift, Category.assoc, Category.assoc, hc' b]
  choose ν hν using fun {i j : R.arrows.category} (a : i ⟶ j) =>
    exists_mapOver_trivial (memberMap a) (γ a)
  obtain ⟨T, e, he⟩ := exists_descended (G := G') hR (fun i => trivial G' (member i))
    (fun a => ν a) (fun i => by
      rw [hν, γ_one, hm1]
      change _ = 𝟙 (member i ⊗ G')
      apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_one])
    (fun {i j l} a b => by
      rw [hν, hν, hν, γ_comp, hm]
      dsimp only [trivial]
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [MonObj.comp_mul, mul_assoc])
  -- the image of a point lying over a member
  have hd : ∀ (i : R.arrows.category) (x : member i ⟶ E.tot), x ≫ E.proj = memberι i →
      ∃! d : member i ⟶ G, lift (s i) d ≫ E.act = x :=
    fun i x hx => E.existsUnique_translation _ _ ((hs i).trans hx.symm)
  choose d hd' using fun i x hx => (hd i x hx).exists
  let ψ (i : R.arrows.category) : member i ⊗ G' ⟶ T.tot := (e i).hom
  have ψ_proj : ∀ i, ψ i ≫ T.proj = fst _ _ ≫ memberι i := fun i => (e i).isPullback.w
  have ψ_map : ∀ {i j} (a : i ⟶ j),
      lift (fst (member i) G' ≫ memberMap a) ((fst _ _ ≫ γ a) * snd _ _) ≫ ψ j = ψ i :=
    fun {i j} a => (congrArg (· ≫ (e j).hom) (hν a).symm).trans (he a)
  have ψ_act : ∀ i (x : member i ⟶ member i) (g h : member i ⟶ G'),
      lift x (g * h) ≫ ψ i = lift (lift x g ≫ ψ i) h ≫ T.act := fun i x g h => by
    have e₁ := lift (lift x g) h ≫= (e i).act_hom
    change lift (lift x g) h ≫ lift (fst _ _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫ ψ i =
      lift (lift x g) h ≫ lift (fst (member i ⊗ G') G' ≫ ψ i) (snd _ _) ≫ T.act at e₁
    simpa [comp_lift_assoc, MonObj.comp_mul] using e₁
  let z (i : R.arrows.category) (x : member i ⟶ E.tot) (hx : x ≫ E.proj = memberι i) :
      member i ⟶ T.tot := lift (𝟙 (member i)) (lift (s i) (d i x hx) ≫ κ) ≫ ψ i
  have z_proj : ∀ i x hx, z i x hx ≫ T.proj = memberι i := fun i x hx => by
    dsimp only [z]
    rw [Category.assoc, ψ_proj, lift_fst_assoc, Category.id_comp]
  have z_map : ∀ {i j} (a : i ⟶ j) x hx hx',
      memberMap a ≫ z j x hx = z i (memberMap a ≫ x) hx' := fun {i j} a x hx hx' => by
    have h : c a * d i _ hx' = memberMap a ≫ d j x hx :=
      (E.existsUnique_translation (memberMap a ≫ s j) (memberMap a ≫ x)
        (by rw [Category.assoc, Category.assoc, hs, hx])).unique
        (by
          change lift _ _ ≫ E.action.act = _
          rw [E.action.act_mul, show lift (memberMap a ≫ s j) (c a) ≫ E.action.act = s i from hc' a]
          exact hd' i _ hx')
        (by rw [← comp_lift, Category.assoc, hd' j x hx])
    have h' := congrArg (fun g => lift (memberMap a ≫ s j) g ≫ κ) h
    rw [hκ, hc' a, ← comp_lift, Category.assoc] at h'
    dsimp only [z]
    rw [← ψ_map a, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, γ, h']
  have z_act : ∀ i x hx g hx',
      z i (lift x g ≫ E.act) hx' = lift (z i x hx) (lift x g ≫ κ) ≫ T.act := fun i x hx g hx' => by
    have h : d i _ hx' = d i x hx * g :=
      (hd i _ hx').unique (hd' i _ hx') (by
        change lift _ _ ≫ E.action.act = _
        rw [E.action.act_mul]
        exact congrArg (fun y => lift y g ≫ E.action.act) (hd' i x hx))
    dsimp only [z]
    rw [h, hκ, ψ_act, hd' i x hx]
  have z_congr : ∀ i {x y} hx hy, x = y → z i x hx = z i y hy := by
    rintro i x _ hx hy rfl; rfl
  -- the map on the total space
  let i₀ : R.arrows.category :=
    R.arrows.categoryMk E.proj.left ⟨_, 𝟙 _, _, Presieve.singleton.mk, Category.id_comp _⟩
  let ι₀ : E.tot ⟶ member i₀ := Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w E.proj))
  let x₀ : member i₀ ⟶ E.tot := Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w E.proj).symm)
  have hx₀ : x₀ ≫ E.proj = memberι i₀ := Over.OverMorphism.ext (Category.id_comp _)
  refine ⟨T, ι₀ ≫ z i₀ x₀ hx₀, ?_, ?_⟩
  · rw [Category.assoc, z_proj]
    exact Over.OverMorphism.ext (Category.id_comp _)
  · let p : E.tot ⊗ G ⟶ Y := fst E.tot G ≫ E.proj
    let i₁ : R.arrows.category :=
      R.arrows.categoryMk p.left ⟨_, (fst E.tot G).left, _, Presieve.singleton.mk, rfl⟩
    let ι₁ : E.tot ⊗ G ⟶ member i₁ := Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w p))
    let j₁ : member i₁ ⟶ E.tot ⊗ G :=
      Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w p).symm)
    let a : i₁ ⟶ i₀ := homMk E.act.left (congrArg (fun f => f.left) E.act_proj)
    let b : i₁ ⟶ i₀ := homMk (fst E.tot G).left rfl
    have ha : E.act ≫ ι₀ = ι₁ ≫ memberMap a := Over.OverMorphism.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    have hb : fst E.tot G ≫ ι₀ = ι₁ ≫ memberMap b := Over.OverMorphism.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    have hj : ι₁ ≫ j₁ = 𝟙 _ := Over.OverMorphism.ext (Category.id_comp _)
    have h₁ : memberMap b ≫ x₀ = j₁ ≫ fst E.tot G := Over.OverMorphism.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    have hab : memberMap a ≫ x₀ = lift (memberMap b ≫ x₀) (j₁ ≫ snd E.tot G) ≫ E.act := by
      rw [h₁, ← comp_lift, lift_fst_snd, Category.comp_id]
      exact Over.OverMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    have hpa : (memberMap a ≫ x₀) ≫ E.proj = memberι i₁ := by
      rw [Category.assoc, hx₀, memberMap_memberι]
    have hpb : (memberMap b ≫ x₀) ≫ E.proj = memberι i₁ := by
      rw [Category.assoc, hx₀, memberMap_memberι]
    rw [← Category.assoc, ha, Category.assoc, z_map a x₀ hx₀ hpa,
      z_congr i₁ hpa (hab ▸ hpa) hab, z_act i₁ _ hpb, ← z_map b x₀ hx₀ hpb,
      comp_lift_assoc, ← Category.assoc ι₁, ← hb, h₁, ← comp_lift_assoc, lift_fst_snd,
      Category.id_comp, reassoc_of% hj, Category.assoc]

end AlgebraicGeometry.SchemeTorsor

end
