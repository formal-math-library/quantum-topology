import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeExtension

/-!
# The cone on a simplicial set

The cone on `L` is the cylinder `L × Δ¹` with its end `1` collapsed to the tip: a simplex is one
of the interval with, when it does not lie at the tip, one of `L`. It deforms onto its tip.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

/-- A simplex of the cone on `L`. -/
@[ext (flat := false)]
structure ConeSimplex (L : SSet.{u}) (m : SimplexCategoryᵒᵖ) where
  /-- The height of the simplex. -/
  height : (Δ[1] : SSet.{u}).obj m
  /-- The simplex of `L` below, unless the simplex lies at the tip. -/
  below : stdSimplex.asOrderHom height 0 = 0 → L.obj m

variable {L X : SSet.{u}}

namespace ConeSimplex

variable {m m' : SimplexCategoryᵒᵖ}

/-- A simplex of the cone with a face not at the tip is not at the tip. -/
theorem start_eq_zero {e : (Δ[1] : SSet.{u}).obj m} {f : m ⟶ m'}
    (h : stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map f e) 0 = 0) :
    stdSimplex.asOrderHom e 0 = 0 :=
  Fin.le_zero_iff.1 (((stdSimplex.asOrderHom e).monotone (Fin.zero_le _)).trans_eq h)

/-- Simplices of the cone agree if their heights and what lies below them do. -/
theorem eq_of {x y : ConeSimplex L m} (h : x.height = y.height)
    (h' : ∀ hx hy, x.below hx = y.below hy) : x = y := by
  obtain ⟨e, g⟩ := x
  obtain ⟨e', g'⟩ := y
  obtain rfl : e = e' := h
  exact congrArg (ConeSimplex.mk e) (funext fun hx ↦ h' hx hx)

end ConeSimplex

/-- The cone on a simplicial set. -/
def cone (L : SSet.{u}) : SSet.{u} where
  obj m := ConeSimplex L m
  map {m m'} f := ↾fun x ↦
    ⟨(Δ[1] : SSet.{u}).map f x.height, fun h ↦ L.map f (x.below (ConeSimplex.start_eq_zero h))⟩
  map_id m := ConcreteCategory.hom_ext _ _ fun x ↦
    ConeSimplex.eq_of (by exact (Δ[1] : SSet.{u}).map_id_apply m x.height)
      fun _ _ ↦ by exact L.map_id_apply m _
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦
    ConeSimplex.eq_of (by exact (Δ[1] : SSet.{u}).map_comp_apply f g x.height)
      fun _ _ ↦ by exact L.map_comp_apply f g _

namespace cone

/-- The cylinder on `L` onto the cone. -/
def body (L : SSet.{u}) : L ⊗ Δ[1] ⟶ cone L where
  app _ := ↾fun x ↦ ⟨x.2, fun _ ↦ x.1⟩
  naturality _ _ _ := rfl

/-- The base of the cone. -/
noncomputable abbrev base (L : SSet.{u}) : L ⟶ cone L := ι₀ ≫ body L

instance (L : SSet.{u}) : Mono (base L) := by
  have : ∀ m, Function.Injective ((base L).app m) := fun m l l' h ↦ by
    have key : ∀ {x y : ConeSimplex L m}, x = y → ∀ hx hy, x.below hx = y.below hy := by
      rintro x _ rfl _ _; rfl
    exact key h rfl rfl
  have : ∀ m, Mono ((base L).app m) := fun m ↦ (mono_iff_injective _).2 (this m)
  exact NatTrans.mono_of_mono_app _

/-- The tip of the cone. -/
def tip (L : SSet.{u}) : (cone L) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 1, fun h ↦ absurd (show (1 : Fin 2) = 0 from h) (by decide)⟩

/-- The part of the cone at the tip. -/
def tipPart (L : SSet.{u}) : (cone L).Subcomplex where
  obj _ := {x | ∀ i, stdSimplex.asOrderHom (ConeSimplex.height x) i = 1}
  map f _ hx i := hx (f.unop.toOrderHom i)

/-- Lifting the height: the cone deforms onto its tip. -/
noncomputable def push (L : SSet.{u}) : cone L ⊗ Δ[1] ⟶ cone L where
  app m := ↾fun (x : (cone L ⊗ Δ[1]).obj m) ↦ ⟨Canon.intervalMax.app m (x.1.height, x.2), fun h ↦
    x.1.below (Fin.le_zero_iff.1 ((le_sup_left : _ ≤ stdSimplex.asOrderHom x.1.height 0 ⊔
      stdSimplex.asOrderHom x.2 0).trans_eq h))⟩
  naturality _ _ _ := rfl

theorem ι₀_push (L : SSet.{u}) : ι₀ ≫ push L = 𝟙 _ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    ?_
  refine ConeSimplex.eq_of (L := L) (m := m) (stdSimplex.objEquiv.injective ?_) fun _ _ ↦ rfl
  ext i
  exact congrArg Fin.val (sup_bot_eq (stdSimplex.asOrderHom x.height i))

theorem tipPart_unionProd_le (L : SSet.{u}) :
    (tipPart L).unionProd Λ[1, Fin.last 1] ≤ (tipPart L).preimage (push L) := by
  rintro m ⟨x, e⟩ hz i
  change stdSimplex.asOrderHom x.height i ⊔ stdSimplex.asOrderHom e i = 1
  rcases hz with ⟨-, he⟩ | ⟨hx, -⟩
  · obtain ⟨c, hc, h⟩ := exists_missing_of_mem_horn (n := 0) he
    have : stdSimplex.asOrderHom e i = 1 := by
      have := h i
      revert this hc
      generalize stdSimplex.asOrderHom e i = z
      fin_cases c <;> fin_cases z <;> simp
    rw [this]; exact sup_top_eq _
  · rw [show stdSimplex.asOrderHom x.height i = 1 from hx i]; exact top_sup_eq _

/-- Moving the base up sweeps out the cylinder. -/
theorem base_push (L : SSet.{u}) : base L ▷ Δ[1] ≫ push L = body L := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    ?_
  refine ConeSimplex.eq_of (L := L) (m := m) (stdSimplex.objEquiv.injective ?_) fun _ _ ↦ rfl
  ext i
  exact congrArg Fin.val (bot_sup_eq (stdSimplex.asOrderHom x.2 i))

/-- A simplex at the tip is degenerate on it. -/
theorem eq_tip_of_mem {m : SimplexCategoryᵒᵖ} {x : (cone L).obj m} (hx : x ∈ (tipPart L).obj m) :
    x = (const (tip L) : cone L ⟶ cone L).app m x := by
  refine ConeSimplex.eq_of (stdSimplex.objEquiv.injective ?_)
    fun hx' _ ↦ absurd ((hx 0).symm.trans hx') (by decide)
  ext i
  exact congrArg Fin.val (hx i)

variable (k : L ⊗ Δ[1] ⟶ X) (z : X _⦋0⦌)

/-- The map out of the cone given by one out of the cylinder which is constant at the end `1`. -/
noncomputable def desc (hk : ι₁ ≫ k = const z) : cone L ⟶ X where
  app m := ↾fun x ↦
    if h : stdSimplex.asOrderHom x.height 0 = 0 then k.app m (x.below h, x.height)
    else X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op z
  naturality m m' f := ConcreteCategory.hom_ext _ _ fun x ↦ by
    change (if h : stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map f x.height) 0 = 0 then
        k.app m' (L.map f (x.below (ConeSimplex.start_eq_zero h)),
          (Δ[1] : SSet.{u}).map f x.height)
        else X.map (SimplexCategory.const m'.unop ⦋0⦌ 0).op z) =
      X.map f (if h : stdSimplex.asOrderHom x.height 0 = 0 then k.app m (x.below h, x.height)
        else X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op z)
    have hz : X.map f (X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op z) =
        X.map (SimplexCategory.const m'.unop ⦋0⦌ 0).op z := by
      rw [← X.map_comp_apply]; rfl
    by_cases h : stdSimplex.asOrderHom x.height 0 = 0
    · rw [dif_pos h]
      refine Eq.trans ?_ (NatTrans.naturality_apply k f _)
      split_ifs with h'
      · rfl
      · refine ((app_end_one k _ fun i ↦ ?_).trans ?_).symm
        · have : 1 ≤ stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map f x.height) 0 :=
            Fin.one_le_of_ne_zero h'
          exact le_antisymm (Fin.le_last _)
            (this.trans ((stdSimplex.asOrderHom _).monotone (Fin.zero_le i)))
        · rw [hk]; rfl
    · rw [dif_neg h, dif_neg fun h' ↦ h (ConeSimplex.start_eq_zero h'), hz]

theorem body_desc (hk : ι₁ ≫ k = const z) : body L ≫ desc k z hk = k := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  by_cases h : stdSimplex.asOrderHom x.2 0 = 0
  · exact dif_pos h
  · refine (dif_neg h).trans (Eq.symm ((app_end_one k x.1 fun i ↦ ?_).trans ?_))
    · exact le_antisymm (Fin.le_last _)
        ((Fin.one_le_of_ne_zero h).trans ((stdSimplex.asOrderHom x.2).monotone (Fin.zero_le i)))
    · rw [hk]; rfl

theorem desc_tip (hk : ι₁ ≫ k = const z) : (desc k z hk).app _ (tip L) = z := by
  have h : ¬ stdSimplex.asOrderHom (ConeSimplex.height (tip L)) 0 = 0 :=
    fun h ↦ absurd (show (1 : Fin 2) = 0 from h) (by decide)
  change (if h : stdSimplex.asOrderHom (ConeSimplex.height (tip L)) 0 = 0 then
    k.app _ ((ConeSimplex.below (tip L) h, ConeSimplex.height (tip L)))
    else X.map (SimplexCategory.const (unop (op ⦋0⦌)) ⦋0⦌ 0).op z) = z
  rw [dif_neg h]
  rw [Subsingleton.elim (SimplexCategory.const (unop (op ⦋0⦌)) ⦋0⦌ 0) (𝟙 _)]
  exact X.map_id_apply _ z

end cone

end SSet
