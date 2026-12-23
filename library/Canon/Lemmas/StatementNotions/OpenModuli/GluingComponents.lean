/-
The components of a system of families in one simplicial direction.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.GluingSystem

/-!
# Components of systems of families

In a system of families over pairs of a simplex and an object, the families over points that are
joined by families over intervals form a system again.

## Main definitions

* `StatementNotions.OpenModuli.GluingSystem.components`: the system of components.
* `StatementNotions.OpenModuli.GluingSystem.restrict`: the families over the values of a functor.
* `StatementNotions.OpenModuli.GluingSystem.comap`: the system of families with a map to those of
  another system.
-/

open CategoryTheory Simplicial ChainFactorization
open scoped Prod

universe u v w

noncomputable section

namespace StatementNotions.OpenModuli.GluingSystem

variable {D : Type*} [Category* D] {L : Type u} (S : GluingSystem.{u, v} (SimplexCategory × D) L)
  {α α' β β' γ γ' : OpenBoundary L} {d d' : D}

/-- Two families over a point are the ends of a family over an interval. -/
def IsJoined (x y : S.Family α β (⦋0⦌, d)) : Prop :=
  ∃ h : S.Family α β (⦋1⦌, d), S.iso _ _ _ x (S.pull (SimplexCategory.δ 1 ×ₘ 𝟙 d) h) ∧
    S.iso _ _ _ y (S.pull (SimplexCategory.δ 0 ×ₘ 𝟙 d) h)

/-- Two families over a point can be joined by finitely many families over intervals. -/
def joined (α β : OpenBoundary L) (d : D) : Setoid (S.Family α β (⦋0⦌, d)) :=
  Relation.EqvGen.setoid S.IsJoined

variable {S}

theorem iso_pull_pull {Δ Δ' : SimplexCategory} (a : Δ ⟶ Δ') (θ : d ⟶ d')
    (h : S.Family α β (Δ', d')) : S.iso _ _ _ (S.pull (𝟙 Δ ×ₘ θ) (S.pull (a ×ₘ 𝟙 d') h))
      (S.pull (a ×ₘ 𝟙 d) (S.pull (𝟙 Δ' ×ₘ θ) h)) := by
  have h1 := S.pull_comp (𝟙 Δ ×ₘ θ) (a ×ₘ 𝟙 d') h
  have h2 := S.pull_comp (a ×ₘ 𝟙 d) (𝟙 Δ' ×ₘ θ) h
  have : (𝟙 Δ ×ₘ θ) ≫ (a ×ₘ 𝟙 d') = (a ×ₘ 𝟙 d) ≫ (𝟙 Δ' ×ₘ θ) := by
    simp [prod_comp]
  rw [this] at h1
  exact (S.iso _ _ _).trans ((S.iso _ _ _).symm h1) h2

/-- The ends of a constant family. -/
theorem iso_pull_constant (a : ⦋0⦌ ⟶ ⦋1⦌) (x : S.Family α β (⦋0⦌, d)) :
    S.iso _ _ _ x (S.pull (a ×ₘ 𝟙 d) (S.pull (SimplexCategory.σ 0 ×ₘ 𝟙 d) x)) := by
  have h := S.pull_comp (a ×ₘ 𝟙 d) (SimplexCategory.σ 0 ×ₘ 𝟙 d) x
  have e : (a ×ₘ 𝟙 d) ≫ (SimplexCategory.σ 0 ×ₘ 𝟙 d) = 𝟙 (⦋0⦌, d) :=
    Prod.hom_ext (Subsingleton.elim _ _) (Category.comp_id _)
  rw [e] at h
  exact (S.iso _ _ _).trans ((S.iso _ _ _).symm (S.pull_id x)) h

theorem joined_of_iso {x y : S.Family α β (⦋0⦌, d)} (h : S.iso _ _ _ x y) : S.joined _ _ _ x y :=
  .rel _ _ ⟨S.pull (SimplexCategory.σ 0 ×ₘ 𝟙 d) x, iso_pull_constant _ x,
    (S.iso _ _ _).trans ((S.iso _ _ _).symm h) (iso_pull_constant _ x)⟩

/-- A map that respects families over intervals respects the components. -/
theorem joined_map {f : S.Family α β (⦋0⦌, d) → S.Family α' β' (⦋0⦌, d')}
    (hf : ∀ x y, S.IsJoined x y → S.IsJoined (f x) (f y)) {x y : S.Family α β (⦋0⦌, d)}
    (h : S.joined _ _ _ x y) : S.joined _ _ _ (f x) (f y) := by
  induction h with
  | rel x y h => exact .rel _ _ (hf x y h)
  | refl x => exact .refl _
  | symm x y _ h => exact .symm _ _ h
  | trans x y z _ _ h h' => exact .trans _ _ _ h h'

/-- A relation between families that determines the third of them does so for the components. -/
theorem joined_of_relation {R : ∀ {c}, S.Family α α' c → S.Family β β' c → S.Family γ γ' c → Prop}
    (hR : ∀ {c} (x : S.Family α α' c) y, ∃ z, R x y z)
    (hiso : ∀ {c} {x x' : S.Family α α' c} {y y' z z'}, R x y z → R x' y' z' → S.iso _ _ _ x x' →
      S.iso _ _ _ y y' → S.iso _ _ _ z z')
    (hpull : ∀ {c c'} (θ : c ⟶ c') {x y z}, R x y z → R (S.pull θ x) (S.pull θ y) (S.pull θ z))
    {x x' : S.Family α α' (⦋0⦌, d)} {y y' z z'} (h : R x y z) (h' : R x' y' z')
    (hx : S.joined _ _ _ x x') (hy : S.joined _ _ _ y y') : S.joined _ _ _ z z' := by
  obtain ⟨w, hw⟩ := hR x' y
  refine (S.joined _ _ _).trans (b := w) ?_ ?_
  · clear h' hy
    induction hx generalizing z w with
    | rel x x' hx =>
      obtain ⟨p, h1, h0⟩ := hx
      obtain ⟨q, hq⟩ := hR p (S.pull (SimplexCategory.σ 0 ×ₘ 𝟙 d) y)
      exact .rel _ _ ⟨q, hiso h (hpull _ hq) h1 (iso_pull_constant _ y),
        hiso hw (hpull _ hq) h0 (iso_pull_constant _ y)⟩
    | refl x => exact joined_of_iso (hiso h hw ((S.iso _ _ _).refl _) ((S.iso _ _ _).refl _))
    | symm x x' _ ih => exact (S.joined _ _ _).symm (ih hw _ h)
    | trans x x'' x' _ _ ih ih' =>
      obtain ⟨u, hu⟩ := hR x'' y
      exact (S.joined _ _ _).trans (ih h _ hu) (ih' hu _ hw)
  · clear h hx
    induction hy generalizing w z' with
    | rel y y' hy =>
      obtain ⟨p, h1, h0⟩ := hy
      obtain ⟨q, hq⟩ := hR (S.pull (SimplexCategory.σ 0 ×ₘ 𝟙 d) x') p
      exact .rel _ _ ⟨q, hiso hw (hpull _ hq) (iso_pull_constant _ x') h1,
        hiso h' (hpull _ hq) (iso_pull_constant _ x') h0⟩
    | refl y => exact joined_of_iso (hiso hw h' ((S.iso _ _ _).refl _) ((S.iso _ _ _).refl _))
    | symm y y' _ ih => exact (S.joined _ _ _).symm (ih hw _ h')
    | trans y y'' y' _ _ ih ih' =>
      obtain ⟨u, hu⟩ := hR x' y''
      exact (S.joined _ _ _).trans (ih hu _ hw) (ih' h' _ hu)

variable (S)

/-- The system of the families over points up to families over intervals. -/
def components : GluingSystem.{u, v} D L where
  Family α β d := S.Family α β (⦋0⦌, d)
  iso := S.joined
  small α β d := by
    have := S.small α β (⦋0⦌, d)
    exact small_of_surjective (f := Quotient.map' (s₁ := S.iso α β (⦋0⦌, d)) (s₂ := S.joined α β d)
      id fun _ _ => joined_of_iso) fun x => by
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
        exact ⟨Quotient.mk _ x, rfl⟩
  pull θ := S.pull (𝟙 ⦋0⦌ ×ₘ θ)
  reverse := S.reverse
  degree := S.degree
  pull_iso θ _ _ := joined_map fun x y ⟨h, h1, h0⟩ => ⟨S.pull (𝟙 ⦋1⦌ ×ₘ θ) h,
    (S.iso _ _ _).trans (S.pull_iso _ h1) (iso_pull_pull _ θ h),
    (S.iso _ _ _).trans (S.pull_iso _ h0) (iso_pull_pull _ θ h)⟩
  pull_id x := joined_of_iso (S.pull_id x)
  pull_comp θ η x := by
    have h := S.pull_comp (𝟙 ⦋0⦌ ×ₘ θ) (𝟙 ⦋0⦌ ×ₘ η) x
    rw [prod_comp, Category.comp_id] at h
    exact joined_of_iso h
  reverse_iso := joined_map fun x y ⟨h, h1, h0⟩ => ⟨S.reverse h,
    (S.iso _ _ _).trans (S.reverse_iso h1) ((S.iso _ _ _).symm (S.pull_reverse _ h)),
    (S.iso _ _ _).trans (S.reverse_iso h0) ((S.iso _ _ _).symm (S.pull_reverse _ h))⟩
  reverse_reverse x := joined_of_iso (S.reverse_reverse x)
  pull_reverse θ x := joined_of_iso (S.pull_reverse _ x)
  degree_iso {_ _ _ x y} h := by
    induction h with
    | rel x y h =>
      obtain ⟨h, h1, h0⟩ := h
      rw [S.degree_iso h1, S.degree_iso h0, S.degree_pull, S.degree_pull]
    | refl x => rfl
    | symm x y _ h => exact h.symm
    | trans x y z _ _ h h' => exact h.trans h'
  degree_reverse := S.degree_reverse
  degree_pull θ x := S.degree_pull _ x
  IsComposite := S.IsComposite
  exists_isComposite := S.exists_isComposite
  isComposite_iso := joined_of_relation S.exists_isComposite S.isComposite_iso S.isComposite_pull
  isComposite_pull θ := S.isComposite_pull _
  isComposite_reverse_left := S.isComposite_reverse_left
  isComposite_reverse_right := S.isComposite_reverse_right
  degree_isComposite := S.degree_isComposite
  IsUnion := S.IsUnion
  exists_isUnion := S.exists_isUnion
  isUnion_iso := joined_of_relation S.exists_isUnion S.isUnion_iso S.isUnion_pull
  isUnion_pull θ := S.isUnion_pull _
  isUnion_reverse_left := S.isUnion_reverse_left
  isUnion_reverse_right := S.isUnion_reverse_right
  degree_isUnion := S.degree_isUnion
  IsStrip := S.IsStrip
  exists_isStrip _ := S.exists_isStrip _
  isStrip_iso h h' := joined_of_iso (S.isStrip_iso h h')
  isStrip_pull θ := S.isStrip_pull _
  degree_isStrip := S.degree_isStrip
  isComposite_assoc := S.isComposite_assoc
  isComposite_strip := S.isComposite_strip
  strip_isComposite := S.strip_isComposite
  isStrip_trans := S.isStrip_trans
  isStrip_union := S.isStrip_union
  interchange h1 h2 h3 h4 h5 h6 := joined_of_iso (S.interchange h1 h2 h3 h4 h5 h6)
  isUnion_assoc h1 h2 h3 h4 h5 h6 h7 h8 := joined_of_iso (S.isUnion_assoc h1 h2 h3 h4 h5 h6 h7 h8)
  isUnion_swap h1 h2 h3 h4 h5 h6 := joined_of_iso (S.isUnion_swap h1 h2 h3 h4 h5 h6)
  isUnion_empty h1 h2 h3 h4 h5 h6 := joined_of_iso (S.isUnion_empty h1 h2 h3 h4 h5 h6)

/-- The families over the values of a functor. -/
def restrict {C C' : Type*} [Category* C] [Category* C'] (S : GluingSystem.{u, v} C L)
    (F : C' ⥤ C) : GluingSystem.{u, v} C' L where
  Family α β c := S.Family α β (F.obj c)
  iso α β c := S.iso α β (F.obj c)
  small α β c := S.small α β (F.obj c)
  pull θ := S.pull (F.map θ)
  reverse := S.reverse
  degree := S.degree
  pull_iso θ := S.pull_iso _
  pull_id x := by
    rw [F.map_id]
    exact S.pull_id x
  pull_comp θ η x := by
    rw [F.map_comp]
    exact S.pull_comp _ _ x
  reverse_iso := S.reverse_iso
  reverse_reverse := S.reverse_reverse
  pull_reverse θ := S.pull_reverse _
  degree_iso := S.degree_iso
  degree_reverse := S.degree_reverse
  degree_pull θ := S.degree_pull _
  IsComposite := S.IsComposite
  exists_isComposite := S.exists_isComposite
  isComposite_iso := S.isComposite_iso
  isComposite_pull θ := S.isComposite_pull _
  isComposite_reverse_left := S.isComposite_reverse_left
  isComposite_reverse_right := S.isComposite_reverse_right
  degree_isComposite := S.degree_isComposite
  IsUnion := S.IsUnion
  exists_isUnion := S.exists_isUnion
  isUnion_iso := S.isUnion_iso
  isUnion_pull θ := S.isUnion_pull _
  isUnion_reverse_left := S.isUnion_reverse_left
  isUnion_reverse_right := S.isUnion_reverse_right
  degree_isUnion := S.degree_isUnion
  IsStrip := S.IsStrip
  exists_isStrip _ := S.exists_isStrip _
  isStrip_iso := S.isStrip_iso
  isStrip_pull θ := S.isStrip_pull _
  degree_isStrip := S.degree_isStrip
  isComposite_assoc := S.isComposite_assoc
  isComposite_strip := S.isComposite_strip
  strip_isComposite := S.strip_isComposite
  isStrip_trans := S.isStrip_trans
  isStrip_union := S.isStrip_union
  interchange := S.interchange
  isUnion_assoc := S.isUnion_assoc
  isUnion_swap := S.isUnion_swap
  isUnion_empty := S.isUnion_empty

/-- Families that map to those of a system, with everything defined by their images, form a
system. -/
def comap {C : Type*} [Category* C] (S : GluingSystem.{u, v} C L)
    {F : OpenBoundary L → OpenBoundary L → C → Type w}
    (f : ∀ {α β c}, F α β c → S.Family α β c) {iso : ∀ α β c, Setoid (F α β c)}
    (hiso : ∀ {α β c} {x y : F α β c}, iso _ _ _ x y ↔ S.iso _ _ _ (f x) (f y))
    {pull : ∀ {α β} {c c' : C}, (c ⟶ c') → F α β c' → F α β c}
    (hpull : ∀ {α β} {c c' : C} (θ : c ⟶ c') (x : F α β c'), f (pull θ x) = S.pull θ (f x))
    {reverse : ∀ {α β c}, F α β c → F α β c}
    (hreverse : ∀ {α β c} (x : F α β c), f (reverse x) = S.reverse (f x))
    {IsComposite : ∀ {α β γ c}, F α β c → F β γ c → F α γ c → Prop}
    (hcomp : ∀ {α β γ c} {x : F α β c} {y : F β γ c} {z : F α γ c},
      IsComposite x y z ↔ S.IsComposite (f x) (f y) (f z))
    (ecomp : ∀ {α β γ c} (x : F α β c) (y : F β γ c), ∃ z, IsComposite x y z)
    {IsUnion : ∀ {α α' β β' c}, F α α' c → F β β' c → F (α.union β) (α'.union β') c → Prop}
    (hunion : ∀ {α α' β β' c} {x : F α α' c} {y : F β β' c} {z : F (α.union β) (α'.union β') c},
      IsUnion x y z ↔ S.IsUnion (f x) (f y) (f z))
    (eunion : ∀ {α α' β β' c} (x : F α α' c) (y : F β β' c), ∃ z, IsUnion x y z)
    {IsStrip : ∀ {α β : OpenBoundary L} {c}, BoundaryIso α.1 β.1 → F α β c → Prop}
    (hstrip : ∀ {α β : OpenBoundary L} {c} {e : BoundaryIso α.1 β.1} {x : F α β c},
      IsStrip e x ↔ S.IsStrip e (f x))
    (estrip : ∀ {α β : OpenBoundary L} (c) (e : BoundaryIso α.1 β.1), ∃ x : F α β c, IsStrip e x) :
    GluingSystem.{u, w} C L where
  Family := F
  iso := iso
  small α β c := by
    have := S.small α β c
    refine small_of_injective (β := Quotient (S.iso α β c))
      (f := Quotient.map f fun _ _ => hiso.1) ?_
    rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound (hiso.2 (Quotient.exact h))
  pull := pull
  reverse := reverse
  degree x := S.degree (f x)
  pull_iso θ x y h := by
    rw [hiso, hpull, hpull]
    exact S.pull_iso θ (hiso.1 h)
  pull_id x := by
    rw [hiso, hpull]
    exact S.pull_id _
  pull_comp θ η x := by
    rw [hiso, hpull, hpull, hpull]
    exact S.pull_comp _ _ _
  reverse_iso h := by
    rw [hiso, hreverse, hreverse]
    exact S.reverse_iso (hiso.1 h)
  reverse_reverse x := by
    rw [hiso, hreverse, hreverse]
    exact S.reverse_reverse _
  pull_reverse θ x := by
    rw [hiso, hreverse, hpull, hpull, hreverse]
    exact S.pull_reverse _ _
  degree_iso h := S.degree_iso (hiso.1 h)
  degree_reverse x := by
    rw [hreverse, S.degree_reverse]
  degree_pull θ x := by
    rw [hpull, S.degree_pull]
  IsComposite := IsComposite
  exists_isComposite := ecomp
  isComposite_iso h h' hx hy := hiso.2 (S.isComposite_iso (hcomp.1 h) (hcomp.1 h') (hiso.1 hx)
    (hiso.1 hy))
  isComposite_pull θ := fun h => by
    rw [hcomp, hpull, hpull, hpull]
    exact S.isComposite_pull θ (hcomp.1 h)
  isComposite_reverse_left h := by
    rw [hcomp, hreverse, hreverse]
    exact S.isComposite_reverse_left (hcomp.1 h)
  isComposite_reverse_right h := by
    rw [hcomp, hreverse, hreverse]
    exact S.isComposite_reverse_right (hcomp.1 h)
  degree_isComposite h := S.degree_isComposite (hcomp.1 h)
  IsUnion := IsUnion
  exists_isUnion := eunion
  isUnion_iso h h' hx hy := hiso.2 (S.isUnion_iso (hunion.1 h) (hunion.1 h') (hiso.1 hx)
    (hiso.1 hy))
  isUnion_pull θ := fun h => by
    rw [hunion, hpull, hpull, hpull]
    exact S.isUnion_pull θ (hunion.1 h)
  isUnion_reverse_left h := by
    rw [hunion, hreverse, hreverse]
    exact S.isUnion_reverse_left (hunion.1 h)
  isUnion_reverse_right h := by
    rw [hunion, hreverse, hreverse]
    exact S.isUnion_reverse_right (hunion.1 h)
  degree_isUnion h := S.degree_isUnion (hunion.1 h)
  IsStrip := IsStrip
  exists_isStrip := estrip
  isStrip_iso h h' := hiso.2 (S.isStrip_iso (hstrip.1 h) (hstrip.1 h'))
  isStrip_pull θ := fun h => by
    rw [hstrip, hpull]
    exact S.isStrip_pull θ (hstrip.1 h)
  degree_isStrip h := S.degree_isStrip (hstrip.1 h)
  isComposite_assoc h h' h'' := hcomp.2 (S.isComposite_assoc (hcomp.1 h) (hcomp.1 h') (hcomp.1 h''))
  isComposite_strip x := fun h => hcomp.2 (S.isComposite_strip _ (hstrip.1 h))
  strip_isComposite x := fun h => hcomp.2 (S.strip_isComposite _ (hstrip.1 h))
  isStrip_trans h h' h'' := hstrip.2 (S.isStrip_trans (hstrip.1 h) (hstrip.1 h') (hcomp.1 h''))
  isStrip_union h h' h'' := hstrip.2 (S.isStrip_union (hstrip.1 h) (hstrip.1 h') (hunion.1 h''))
  interchange h1 h2 h3 h4 h5 h6 := by
    rw [hiso, apply_ite f, hreverse]
    exact S.interchange (hunion.1 h1) (hunion.1 h2) (hcomp.1 h3) (hcomp.1 h4) (hcomp.1 h5)
      (hunion.1 h6)
  isUnion_assoc h1 h2 h3 h4 h5 h6 h7 h8 := hiso.2 (S.isUnion_assoc (hunion.1 h1) (hunion.1 h2)
    (hstrip.1 h3) (hcomp.1 h4) (hunion.1 h5) (hunion.1 h6) (hstrip.1 h7) (hcomp.1 h8))
  isUnion_swap h1 h2 h3 h4 h5 h6 := by
    rw [hiso, apply_ite f, hreverse]
    exact S.isUnion_swap (hunion.1 h1) (hstrip.1 h2) (hcomp.1 h3) (hunion.1 h4) (hstrip.1 h5)
      (hcomp.1 h6)
  isUnion_empty h1 h2 h3 h4 h5 h6 := hiso.2 (S.isUnion_empty (hstrip.1 h1) (hunion.1 h2)
    (hstrip.1 h3) (hcomp.1 h4) (hstrip.1 h5) (hcomp.1 h6))

end StatementNotions.OpenModuli.GluingSystem
