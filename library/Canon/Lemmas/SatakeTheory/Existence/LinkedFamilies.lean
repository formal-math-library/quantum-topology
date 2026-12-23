import Canon.AlgebraicTopology.Quasicategory.LeftFibration.Basic
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Families of simplices that are linked over parts of a base

For maps `b : B ⟶ S` and `v : K ⟶ S` a simplex of `K` carries families of simplices of `B` over
the same simplex of `S`, one for each label.  Let there be for each pair of labels a set of
vertices of `K` at which they are linked, closed under sources of edges.  The families that agree
on every face at all of whose vertices two labels are linked are left fibred over `K` when `b` is
a left fibration.  Over the tuples of points of a curve, with the classifying space of a group as
`B` and labels linked where their points meet, they are the tuples with a bundle for each cluster.

See more: Beilinson–Drinfeld, *Chiral algebras*, Section 3.4.

## Main definitions and results

* `SatakeTheory.labelledFamilies`, `SatakeTheory.linkedFamilies`: the families.
* `SatakeTheory.linkedFamilies.lift`: maps into them.
* `SatakeTheory.leftFibrations_linkedFamilies`: they are left fibred over `K`.
* `SatakeTheory.leftFibrations_linkedFamilies_map`: those of a left fibration over `B` are left fibred
  over those of `B`.
* `SatakeTheory.isPullback_linkedFamilies`: base change.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat Limits

namespace SatakeTheory

variable {S K B : SSet.{u}} (b : B ⟶ S) (v : K ⟶ S) (J : Type)

/-- The simplices of `K` with one simplex of `B` over the same parameters for each label. -/
def labelledFamilies : SSet.{u} where
  obj n := {x : K.obj n × (J → B.obj n) // ∀ j, b.app n (x.2 j) = v.app n x.1}
  map θ := ↾fun x => ⟨(K.map θ x.1.1, fun j => B.map θ (x.1.2 j)), fun j => by
    change b.app _ (B.map θ (x.1.2 j)) = v.app _ (K.map θ x.1.1)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, x.2 j]⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Prod.ext (K.map_id_apply n x.1.1)
    (funext fun j => B.map_id_apply n (x.1.2 j)))
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
    (Prod.ext (K.map_comp_apply θ θ' x.1.1) (funext fun j => B.map_comp_apply θ θ' (x.1.2 j)))

namespace labelledFamilies

/-- The simplex of the base. -/
def proj : labelledFamilies b v J ⟶ K where
  app _ := ↾fun x => x.1.1
  naturality _ _ _ := rfl

variable {J} in
/-- The member with a given label. -/
def member (j : J) : labelledFamilies b v J ⟶ B where
  app _ := ↾fun x => x.1.2 j
  naturality _ _ _ := rfl

variable {J} in
/-- The members lie over the simplex of the base. -/
@[reassoc]
theorem member_comp (j : J) : member b v j ≫ b = proj b v J ≫ v := by
  ext n x
  exact x.2 j

end labelledFamilies

variable {J} (Λ : J → J → Set (K _⦋0⦌))

/-- **The linked families**: the families that agree on every face at all of whose vertices two
labels are linked. -/
def linkedFamilies : (labelledFamilies b v J).Subcomplex where
  obj n := {x | ∀ (i j : J) (m : SimplexCategoryᵒᵖ) (θ : n ⟶ m),
    K.map θ x.1.1 ∈ (fullSubcomplex K (Λ i j)).obj m → B.map θ (x.1.2 i) = B.map θ (x.1.2 j)}
  map θ x hx i j m θ' h := by
    have h' := hx i j m (θ ≫ θ') (by rw [K.map_comp_apply]; exact h)
    rw [B.map_comp_apply, B.map_comp_apply] at h'
    exact h'

namespace linkedFamilies

/-- The simplex of the base. -/
abbrev proj : (linkedFamilies b v Λ : SSet.{u}) ⟶ K :=
  (linkedFamilies b v Λ).ι ≫ labelledFamilies.proj b v J

/-- The member with a given label. -/
abbrev member (j : J) : (linkedFamilies b v Λ : SSet.{u}) ⟶ B :=
  (linkedFamilies b v Λ).ι ≫ labelledFamilies.member b v j

/-- The members lie over the simplex of the base. -/
@[reassoc]
theorem member_comp (j : J) : member b v Λ j ≫ b = proj b v Λ ≫ v := by
  rw [Category.assoc, labelledFamilies.member_comp, Category.assoc]

variable {b v Λ} {X : SSet.{u}}

/-- Two linked members agree. -/
theorem member_app_eq {n : SimplexCategoryᵒᵖ} (x : (linkedFamilies b v Λ : SSet.{u}).obj n)
    {i j : J} (h : (proj b v Λ).app n x ∈ (fullSubcomplex K (Λ i j)).obj n) :
    (member b v Λ i).app n x = (member b v Λ j).app n x := by
  have := x.2 i j n (𝟙 n) (by rw [K.map_id_apply]; exact h)
  rwa [B.map_id_apply, B.map_id_apply] at this

variable (k : X ⟶ K) (s : J → (X ⟶ B)) (hs : ∀ j, s j ≫ b = k ≫ v)
  (h : ∀ (i j : J) {n : SimplexCategoryᵒᵖ} (x : X.obj n),
    k.app n x ∈ (fullSubcomplex K (Λ i j)).obj n → (s i).app n x = (s j).app n x)

/-- **Maps into the linked families** from families of maps. -/
def lift : X ⟶ (linkedFamilies b v Λ : SSet.{u}) where
  app n := ↾fun x => ⟨⟨(k.app n x, fun j => (s j).app n x), fun j =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (hs j) n) x⟩, fun i j m θ hθ => by
      change B.map θ ((s i).app n x) = B.map θ ((s j).app n x)
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
      refine h i j _ ?_
      rw [NatTrans.naturality_apply]
      exact hθ⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Subtype.ext
    (Prod.ext (NatTrans.naturality_apply k θ x)
      (funext fun j => NatTrans.naturality_apply (s j) θ x)))

/-- The simplex of the base of a lift. -/
@[reassoc (attr := simp)]
theorem lift_proj : lift k s hs h ≫ proj b v Λ = k := rfl

/-- The members of a lift. -/
@[reassoc (attr := simp)]
theorem lift_member (j : J) : lift k s hs h ≫ member b v Λ j = s j := rfl

omit hs h k s in
/-- Maps into the linked families are determined by their members. -/
theorem hom_ext {f g : X ⟶ (linkedFamilies b v Λ : SSet.{u})}
    (h₀ : f ≫ proj b v Λ = g ≫ proj b v Λ)
    (h₁ : ∀ j, f ≫ member b v Λ j = g ≫ member b v Λ j) : f = g :=
  NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (Subtype.ext
    (Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ n) x)
      (funext fun j => ConcreteCategory.congr_hom (NatTrans.congr_app (h₁ j) n) x))))

end linkedFamilies

/-- The map of linked families given by a map of the family. -/
def linkedFamilies.map {P : SSet.{u}} {π : P ⟶ B} {b : B ⟶ S} {b' : P ⟶ S} (h : π ≫ b = b')
    (v : K ⟶ S) (Λ : J → J → Set (K _⦋0⦌)) :
    (linkedFamilies b' v Λ : SSet.{u}) ⟶ linkedFamilies b v Λ :=
  lift (proj b' v Λ) (fun j => member b' v Λ j ≫ π)
    (fun j => by rw [Category.assoc, h, member_comp])
    fun _ _ n x hx => congrArg (π.app n) (member_app_eq x hx)

/-- **Linked families of a left fibration** are left fibred over those of its base. -/
theorem leftFibrations_linkedFamilies_map {P : SSet.{u}} {π : P ⟶ B} {b : B ⟶ S} {b' : P ⟶ S}
    (h : π ≫ b = b') (v : K ⟶ S) {Λ : J → J → Set (K _⦋0⦌)} (hπ : leftFibrations π)
    (hΛ : ∀ (i j : J) {x y : K _⦋0⦌}, SSet.Edge x y → y ∈ Λ i j → x ∈ Λ i j) :
    leftFibrations (linkedFamilies.map h v Λ) := by
  rintro _ _ _ ⟨l, hl⟩
  rename_i n
  refine ⟨fun {f g} sq => ?_⟩
  have hex : ∀ (a : (Λ[n + 1, l] : SSet.{u}) ⟶ P) (m : (Δ[n + 1] : SSet.{u}) ⟶ B),
      a ≫ π = Λ[n + 1, l].ι ≫ m →
        ∃ c : (Δ[n + 1] : SSet.{u}) ⟶ P, Λ[n + 1, l].ι ≫ c = a ∧ c ≫ π = m := fun a m ha => by
    have := hπ _ (leftHornInclusions.intro l hl)
    have sq' : CommSq a Λ[n + 1, l].ι π m := ⟨ha⟩
    exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  choose c hc hcπ using hex
  let a := fun j => f ≫ linkedFamilies.member b' v Λ j
  let m := fun j => g ≫ linkedFamilies.member b v Λ j
  have ha : ∀ j, a j ≫ π = Λ[n + 1, l].ι ≫ m j := fun j =>
    congrArg (· ≫ linkedFamilies.member b v Λ j) sq.w
  have hac : ∀ {i j}, a i = a j → m i = m j → c (a i) (m i) (ha i) = c (a j) (m j) (ha j) :=
    fun {i j} h h' => by congr!
  let κ := g ≫ linkedFamilies.proj b v Λ
  have hw : ∀ {d : SimplexCategoryᵒᵖ} (y : (Λ[n + 1, l] : SSet.{u}).obj d),
      (linkedFamilies.proj b' v Λ).app d (f.app d y) = κ.app d y.1 := fun y =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (sq.w =≫ linkedFamilies.proj b v Λ) _) y
  refine ⟨⟨⟨linkedFamilies.lift κ (fun j => c (a j) (m j) (ha j)) (fun j => ?_)
    (fun i j d x hx => ?_), ?_, ?_⟩⟩⟩
  · rw [← h, ← Category.assoc, hcπ]
    exact congrArg (g ≫ ·) (linkedFamilies.member_comp b v Λ j)
  · by_cases hd : x ∈ (Λ[n + 1, l] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d
    · have h₁ : ∀ j, (c (a j) (m j) (ha j)).app d x = (a j).app d ⟨x, hd⟩ := fun j =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (hc (a j) (m j) (ha j)) d) ⟨x, hd⟩
      rw [h₁, h₁]
      exact linkedFamilies.member_app_eq (f.app d ⟨x, hd⟩) ((hw ⟨x, hd⟩).symm ▸ hx)
    · -- the last vertex is linked, so the horns agree
      rw [mem_horn_iff, not_not] at hd
      obtain ⟨q, hq⟩ | h := Set.eq_univ_iff_forall.1 hd (Fin.last (n + 1))
      · have hlast : κ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) ∈ Λ i j := by
          refine Set.mem_of_eq_of_mem ?_ (hx (SimplexCategory.const ⦋0⦌ d.unop q))
          rw [← NatTrans.naturality_apply]
          refine congrArg (κ.app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.injective ?_)
          rw [Equiv.apply_symm_apply]
          exact hq.symm
        have hall : ∀ y : (Δ[n + 1] : SSet.{u}) _⦋0⦌, κ.app _ y ∈ Λ i j := fun y => by
          obtain ⟨y, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
          refine hΛ i j (SSet.Edge.mk (κ.app _ (stdSimplex.edge (n + 1) y (Fin.last _)
            (Fin.le_last y))) ?_ ?_) hlast
          · rw [← SSet.δ_naturality_apply]
            exact congrArg (κ.app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.injective rfl)
          · rw [← SSet.δ_naturality_apply]
            exact congrArg (κ.app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.injective rfl)
        refine congrArg (fun z : (Δ[n + 1] : SSet.{u}) ⟶ P => z.app d x) (hac ?_ ?_)
        · ext d y
          refine linkedFamilies.member_app_eq (f.app d y) ((hw y).symm ▸ fun e => ?_)
          rw [← NatTrans.naturality_apply]
          exact hall _
        · ext d y
          refine linkedFamilies.member_app_eq (g.app d y) fun e => ?_
          change K.map e.op (κ.app d y) ∈ Λ i j
          rw [← NatTrans.naturality_apply]
          exact hall _
      · exact absurd h hl.ne'
  · exact linkedFamilies.hom_ext (sq.w =≫ linkedFamilies.proj b v Λ).symm fun j => hc _ _ _
  · exact linkedFamilies.hom_ext rfl fun j => hcπ _ _ _

/-- **The linked families are left fibred** over the base. -/
theorem leftFibrations_linkedFamilies (hb : leftFibrations b)
    (hΛ : ∀ (i j : J) {x y : K _⦋0⦌}, SSet.Edge x y → y ∈ Λ i j → x ∈ Λ i j) :
    leftFibrations (linkedFamilies.proj b v Λ) := by
  let e : K ⟶ (linkedFamilies (𝟙 S) v Λ : SSet.{u}) := linkedFamilies.lift (𝟙 K) (fun _ => v)
    (fun _ => rfl) fun _ _ _ _ _ => rfl
  have : IsIso (linkedFamilies.proj (𝟙 S) v Λ) := ⟨e, linkedFamilies.hom_ext rfl fun j =>
    (linkedFamilies.member_comp (𝟙 S) v Λ j).symm, rfl⟩
  exact MorphismProperty.RespectsIso.postcomp leftHornInclusions.rlp
    (linkedFamilies.proj (𝟙 S) v Λ) _
      (leftFibrations_linkedFamilies_map (Category.comp_id b) v hb hΛ)

section BaseChange

variable {K' : SSet.{u}} (r : K' ⟶ K)

/-- The linked families over a new base. -/
def linkedFamilies.baseMap :
    (linkedFamilies b (r ≫ v) (fun i j => r.app (op ⦋0⦌) ⁻¹' Λ i j) : SSet.{u}) ⟶
      linkedFamilies b v Λ :=
  lift (proj b (r ≫ v) _ ≫ r) (member b (r ≫ v) _)
    (fun j => (member_comp b (r ≫ v) _ j).trans (Category.assoc _ _ _).symm)
    fun i j _ x hx => member_app_eq x fun e => by
      have h := hx e
      rw [NatTrans.comp_app_apply, ← NatTrans.naturality_apply] at h
      exact h

/-- **Base change of linked families.** -/
theorem isPullback_linkedFamilies :
    IsPullback (linkedFamilies.baseMap b v Λ r) (linkedFamilies.proj b (r ≫ v) _)
      (linkedFamilies.proj b v Λ) r := by
  refine ⟨⟨linkedFamilies.lift_proj _ _ _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => linkedFamilies.lift s.snd (fun j => s.fst ≫ linkedFamilies.member b v Λ j)
      (fun j => ?_) fun i j n x hx => ?_) (fun s => ?_) (fun s => ?_) fun s m h₁ h₂ => ?_⟩⟩
  · rw [Category.assoc, linkedFamilies.member_comp, ← Category.assoc, s.condition, Category.assoc]
  · refine linkedFamilies.member_app_eq (s.fst.app n x) fun e => ?_
    have h := hx e
    have hw := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) x
    rw [NatTrans.comp_app_apply] at hw
    rw [hw, NatTrans.comp_app_apply, ← NatTrans.naturality_apply]
    exact h
  · refine linkedFamilies.hom_ext ?_ fun j => rfl
    exact s.condition.symm
  · rfl
  · exact linkedFamilies.hom_ext h₂ fun j => congrArg (· ≫ linkedFamilies.member b v Λ j) h₁

end BaseChange

end SatakeTheory
