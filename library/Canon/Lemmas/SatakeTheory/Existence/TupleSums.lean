import Canon.Lemmas.SatakeTheory.Existence.StepTuples
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Sums in the members of a tuple

Let a category lie over the operators of the factorisation operad and have tuples over steps.  When
maps out of a tuple keep a sum in one of its members, they keep it in all its members: a map out of
a tuple of sums is a family of maps out of the tuples of summands.

See more: Lurie, *Higher algebra*, Section 3.1.1.

## Main definitions and results

* `SatakeTheory.HasStepTuples.exists_tupleFunctor`: tuples are functorial in their members.
* `SatakeTheory.IsSumOver P X i`: maps out of an object over `X` are families of maps.
* `SatakeTheory.KeepsSums P κ`: a sum is kept in each member of a tuple.
* `SatakeTheory.KeepsSums.isSumOver_tuple`: it is kept in all members.
-/

universe w v u

open CategoryTheory Functor InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}

/-- **Tuples are functorial** in their members. -/
theorem HasStepTuples.exists_tupleFunctor (hP : HasStepTuples P) {J : Type*} [Category* J]
    (O : J ⥤ 𝒳) (hO : ∀ {i j} (f : i ⟶ j), P.IsHomLift (𝟙 (steps 1)) (O.map f)) (p : ℕ) :
    ∃ (T : (Fin p → J) ⥤ 𝒳) (m : ∀ z a, T.obj z ⟶ O.obj (z a)), (∀ z, P.obj (T.obj z) = steps p) ∧
      (∀ z a, P.IsStronglyCocartesian (singleStep a) (m z a)) ∧
      (∀ {z z'} (f : z ⟶ z'), P.IsHomLift (𝟙 (steps p)) (T.map f)) ∧
      ∀ {z z'} (f : z ⟶ z') a, T.map f ≫ m z' a = m z a ≫ O.map (f a) := by
  have hO' : ∀ j, P.obj (O.obj j) = steps 1 := fun j =>
    IsHomLift.domain_eq P (𝟙 (steps 1)) (O.map (𝟙 j))
  choose T m hT hm using fun z : Fin p → J => hP.exists_tuple (fun a => O.obj (z a))
    fun a => hO' (z a)
  have hφ : ∀ {z z' : Fin p → J} (f : z ⟶ z') a,
      P.IsHomLift (𝟙 (steps p) ≫ singleStep a) (m z a ≫ O.map (f a)) := fun {z z'} f a => by
    have := hO (f a)
    have : P.IsHomLift (singleStep a ≫ 𝟙 (steps 1)) (m z a ≫ O.map (f a)) := inferInstance
    rwa [Category.comp_id, ← Category.id_comp (singleStep a)] at this
  choose φ hφl hφu using fun {z z' : Fin p → J} (f : z ⟶ z') => hP.existsUnique_lift (m z') (hT z')
    (hm z') (𝟙 (steps p)) (hT z) (fun a => m z a ≫ O.map (f a)) (hφ f)
  refine ⟨{ obj := T, map := φ, map_id := fun z => ?_, map_comp := fun {z z' z''} f g => ?_ }, m,
    hT, hm, fun f => (hφl f).1, fun f a => (hφl f).2 a⟩
  · exact (hφu (𝟙 z) _ ⟨IsHomLift.id (hT z), fun a => by simp⟩).symm
  · have := (hφl f).1
    have := (hφl g).1
    refine (hφu (f ≫ g) _ ⟨?_, fun a => ?_⟩).symm
    · have : P.IsHomLift (𝟙 (steps p) ≫ 𝟙 (steps p)) (φ f ≫ φ g) := inferInstance
      rwa [Category.comp_id] at this
    · rw [Category.assoc, (hφl g).2 a, ← Category.assoc, (hφl f).2 a, Category.assoc, ← O.map_comp]
      rfl

/-- **Tuples with the same members** are isomorphic over them. -/
theorem HasStepTuples.exists_iso (hP : HasStepTuples P) {p : ℕ} {Z Z' : 𝒳} {A : Fin p → 𝒳}
    (a : ∀ i, Z ⟶ A i) (a' : ∀ i, Z' ⟶ A i) (hZ : P.obj Z = steps p) (hZ' : P.obj Z' = steps p)
    (ha : ∀ i, P.IsStronglyCocartesian (singleStep i) (a i))
    (ha' : ∀ i, P.IsStronglyCocartesian (singleStep i) (a' i)) :
    ∃ e : Z ≅ Z', P.IsHomLift (𝟙 (steps p)) e.hom ∧ ∀ i, e.hom ≫ a' i = a i := by
  have hl : ∀ {Y : 𝒳} (y : ∀ i, Y ⟶ A i), (∀ i, P.IsStronglyCocartesian (singleStep i) (y i)) →
      ∀ i, P.IsHomLift (𝟙 (steps p) ≫ singleStep i) (y i) := fun y hy i => by
    rw [Category.id_comp]
    exact (hy i).toIsHomLift
  obtain ⟨x, ⟨hx, hxa⟩, -⟩ := hP.existsUnique_lift a' hZ' ha' (𝟙 _) hZ a (hl a ha)
  obtain ⟨y, ⟨hy, hya⟩, -⟩ := hP.existsUnique_lift a hZ ha (𝟙 _) hZ' a' (hl a' ha')
  refine ⟨⟨x, y, ?_, ?_⟩, hx, hxa⟩
  · refine (hP.existsUnique_lift a hZ ha (𝟙 _) hZ a (hl a ha)).unique ⟨?_, fun i => ?_⟩
      ⟨IsHomLift.id hZ, fun i => Category.id_comp _⟩
    · exact Category.comp_id (𝟙 (steps p)) ▸ (inferInstance : P.IsHomLift (𝟙 _ ≫ 𝟙 _) (x ≫ y))
    · rw [Category.assoc, hya, hxa]
  · refine (hP.existsUnique_lift a' hZ' ha' (𝟙 _) hZ' a' (hl a' ha')).unique ⟨?_, fun i => ?_⟩
      ⟨IsHomLift.id hZ', fun i => Category.id_comp _⟩
    · exact Category.comp_id (𝟙 (steps p)) ▸ (inferInstance : P.IsHomLift (𝟙 _ ≫ 𝟙 _) (y ≫ x))
    · rw [Category.assoc, hxa, hya]

variable {Λ : Type*} {E : Λ → 𝒳} {K : 𝒳}

variable (P) in
/-- Maps out of an object over `X` to objects over one colour, over operators that use all colours
of `X`, are families of maps out of other objects over `X`. -/
def IsSumOver (X : FactorisationOperad.{w}) {F : Λ → 𝒳} {S : 𝒳} (i : ∀ l, F l ⟶ S) : Prop :=
  ∀ ⦃c : FactorisationColour.{w}⦄ ⦃D : 𝒳⦄ (f : X ⟶ single c), (∀ a, f.index a ≠ none) →
    P.obj D = single c → ∀ φ : ∀ l, F l ⟶ D, (∀ l, P.IsHomLift f (φ l)) →
      ∃! ψ : S ⟶ D, P.IsHomLift f ψ ∧ ∀ l, i l ≫ ψ = φ l

variable (P) in
/-- Maps out of a tuple over steps keep a sum in one of its members. -/
def KeepsSums (κ : ∀ l, E l ⟶ K) : Prop :=
  ∀ ⦃p : ℕ⦄ (b : Fin p) ⦃S : 𝒳⦄ ⦃F : Λ → 𝒳⦄ (i : ∀ l, F l ⟶ S) (k : S ⟶ K) (e : ∀ l, F l ⟶ E l),
    (∀ l, P.IsHomLift (𝟙 (steps p)) (i l)) → P.IsStronglyCocartesian (singleStep b) k →
    (∀ l, P.IsStronglyCocartesian (singleStep b) (e l)) → (∀ l, i l ≫ k = e l ≫ κ l) →
    (∀ a, a ≠ b → ∃ (M : 𝒳) (m : S ⟶ M), P.IsStronglyCocartesian (singleStep a) m ∧
      ∀ l, P.IsStronglyCocartesian (singleStep a) (i l ≫ m)) →
    IsSumOver P (steps p) i

/-- A sum kept in the members of tuples is a sum. -/
theorem KeepsSums.isSumOver {κ : ∀ l, E l ⟶ K} (h : KeepsSums P κ) (hK : P.obj K = steps 1)
    (hκ : ∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l)) : IsSumOver P (steps 1) κ := by
  have e : singleStep (0 : Fin 1) = 𝟙 (steps.{w} 1) :=
    (Category.id_comp _).symm.trans (comp_singleStep_zero (𝟙 _))
  have key : ∀ {D : 𝒳}, P.obj D = steps 1 →
      P.IsStronglyCocartesian (singleStep (0 : Fin 1)) (𝟙 D) := fun hD => by
    have := IsHomLift.id (p := P) hD
    rw [e]
    infer_instance
  exact h (0 : Fin 1) κ (𝟙 K) (fun l => 𝟙 (E l)) hκ (key hK)
    (fun l => key (IsHomLift.domain_eq P (𝟙 (steps 1)) (κ l))) (fun l => by simp)
    fun a ha => absurd (Subsingleton.elim a 0) ha

/-- A universal arrow followed by an isomorphism is universal. -/
theorem isStronglyCocartesian_comp_isIso {R S : FactorisationOperad.{w}} {A B C : 𝒳} (f : R ⟶ S)
    (φ : A ⟶ B) [P.IsStronglyCocartesian f φ] (e : B ⟶ C) [IsIso e] [P.IsHomLift (𝟙 S) e] :
    P.IsStronglyCocartesian f (φ ≫ e) := by
  have := IsStronglyCocartesian.comp (p := P) (f := f) (g := 𝟙 S) (φ := φ) (ψ := e)
  rwa [Category.comp_id] at this

open Limits WidePullbackShape

/-- A summand in each member. -/
abbrev summandAt {p : ℕ} (x : Fin p → Λ) : Fin p → WidePullbackShape Λ :=
  fun a => some (x a)

/-- Maps out of a tuple of summands and of the sum are families of maps out of the tuples of
summands. -/
theorem KeepsSums.existsUnique_tuple {κ : ∀ l, E l ⟶ K} (h : KeepsSums P κ) {p : ℕ}
    {T : (Fin p → WidePullbackShape Λ) ⥤ 𝒳}
    {m : ∀ z a, T.obj z ⟶ (wideCospan K E κ).obj (z a)}
    (hκ : ∀ {j j'} (g : j ⟶ j'), P.IsHomLift (𝟙 (steps 1)) ((wideCospan K E κ).map g))
    (hm : ∀ z a, P.IsStronglyCocartesian (singleStep a) (m z a))
    (hT : ∀ {z z'} (g : z ⟶ z'), P.IsHomLift (𝟙 (steps p)) (T.map g))
    (hTm : ∀ {z z'} (g : z ⟶ z') a, T.map g ≫ m z' a = m z a ≫ (wideCospan K E κ).map (g a))
    {c : FactorisationColour.{w}} {D : 𝒳} (f : steps p ⟶ single c) (hf : ∀ a, f.index a ≠ none)
    (hD : P.obj D = single c) (φ : ∀ x : Fin p → Λ, T.obj (summandAt x) ⟶ D)
    (hφ : ∀ x, P.IsHomLift f (φ x)) (z : Fin p → WidePullbackShape Λ) :
    ∃! ψ : T.obj z ⟶ D, P.IsHomLift f ψ ∧ ∀ x (g : summandAt x ⟶ z), T.map g ≫ ψ = φ x := by
  classical
  induction hn : (Finset.univ.filter fun a => z a = none).card using Nat.strong_induction_on
    generalizing z with
  | _ n ih =>
    by_cases hz : ∃ b, z b = none
    · obtain ⟨b, hb⟩ := hz
      -- the tuples with a summand at `b`
      let y : Λ → Fin p → WidePullbackShape Λ := fun l => Function.update z b (some l)
      have hy : ∀ l, y l b = some l := fun l => Function.update_self _ _ _
      have hy' : ∀ l a, a ≠ b → y l a = z a := fun l a ha => Function.update_of_ne ha _ _
      have hu : ∀ l a, Nonempty (y l a ⟶ z a) := fun l a => by
        by_cases ha : a = b
        · subst ha
          rw [hy, hb]
          exact ⟨Hom.term l⟩
        · rw [hy' l a ha]
          exact ⟨𝟙 _⟩
      let u : ∀ l, y l ⟶ z := fun l a => (hu l a).some
      choose ψ hψ hψu using fun l => ih (Finset.univ.filter fun a => y l a = none).card (by
        rw [← hn]
        have hbl : y l b ≠ none := fun h' => Option.some_ne_none l ((hy l).symm.trans h')
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun a ha => ?_).2
          ⟨b, by simp [hb], by simp [hbl]⟩)
        have ha' := (Finset.mem_filter.1 ha).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ a,
          (hy' l a fun hab => hbl (hab ▸ ha')).symm.trans ha'⟩) (y l) rfl
      have eK : (wideCospan K E κ).obj (z b) = K := congrArg (wideCospan K E κ).obj hb
      have eE : ∀ l, (wideCospan K E κ).obj (y l b) = E l := fun l =>
        congrArg (wideCospan K E κ).obj (hy l)
      have hsum : IsSumOver P (steps p) fun l => T.map (u l) := by
        refine h b _ (m z b ≫ eqToHom eK) (fun l => m (y l) b ≫ eqToHom (eE l)) (fun l => hT _)
          ?_ (fun l => ?_) (fun l => ?_) fun a ha => ⟨_, m z a, hm z a, fun l => ?_⟩
        · have := IsHomLift.eqToHom_domain_lift_id (p := P) eK
            (IsHomLift.codomain_eq P (singleStep b) (m z b))
          exact isStronglyCocartesian_comp_isIso _ _ _
        · have := IsHomLift.eqToHom_domain_lift_id (p := P) (eE l)
            (IsHomLift.codomain_eq P (singleStep b) (m (y l) b))
          exact isStronglyCocartesian_comp_isIso _ _ _
        · have key : ∀ {j j' : WidePullbackShape Λ} (_ : j = some l) (_ : j' = none) (g : j ⟶ j')
              (e : (wideCospan K E κ).obj j' = K) (e' : (wideCospan K E κ).obj j = E l),
              (wideCospan K E κ).map g ≫ eqToHom e = eqToHom e' ≫ κ l := by
            rintro _ _ rfl rfl g _ _
            obtain rfl : g = Hom.term l := Subsingleton.elim _ _
            exact (Category.comp_id _).trans (Category.id_comp _).symm
          rw [← Category.assoc, hTm, Category.assoc, key (hy l) hb _ eK (eE l), Category.assoc]
        · rw [hTm]
          obtain e : u l a = eqToHom (hy' l a ha) := Subsingleton.elim _ _
          have : IsIso (u l a) := e ▸ inferInstance
          have := hκ (u l a)
          exact isStronglyCocartesian_comp_isIso _ _ _
      obtain ⟨Ψ, ⟨hΨ, hΨc⟩, hΨu⟩ := hsum f hf hD ψ fun l => (hψ l).1
      refine ⟨Ψ, ⟨hΨ, fun x g => ?_⟩, fun Ψ' ⟨h₁, h₂⟩ => hΨu Ψ' ⟨h₁, fun l => ?_⟩⟩
      · have hg : ∀ a, Nonempty (summandAt x a ⟶ y (x b) a) := fun a => by
          by_cases ha : a = b
          · subst ha
            rw [hy]
            exact ⟨𝟙 _⟩
          · rw [hy' _ a ha]
            exact ⟨g a⟩
        obtain rfl : g = (fun a => (hg a).some : summandAt x ⟶ y (x b)) ≫ u (x b) :=
          funext fun a => Subsingleton.elim _ _
        rw [T.map_comp, Category.assoc, hΨc, (hψ _).2]
      · have := hT (u l)
        refine hψu l _ ⟨?_, fun x g => ?_⟩
        · have : P.IsHomLift (𝟙 (steps p) ≫ f) (T.map (u l) ≫ Ψ') := inferInstance
          rwa [Category.id_comp] at this
        · rw [← Category.assoc, ← T.map_comp, h₂]
    · have hz' : ∀ a, ∃ l, z a = some l := fun a =>
        Option.ne_none_iff_exists'.1 fun h' => hz ⟨a, h'⟩
      choose x hx using hz'
      obtain rfl : z = summandAt x := funext hx
      refine ⟨φ x, ⟨hφ x, fun x' g => ?_⟩, fun ψ hψ => ?_⟩
      · obtain rfl : x' = x := funext fun a => by
          have key : ∀ {j j' : Λ} (_ : WidePullbackShape.Hom (some j) (some j')), j = j' := by
            rintro j _ ⟨⟩
            rfl
          exact key (g a)
        obtain rfl : g = 𝟙 _ := funext fun a => Subsingleton.elim _ _
        rw [T.map_id, Category.id_comp]
      · rw [← hψ.2 x (𝟙 _), T.map_id, Category.id_comp]

/-- **A sum is kept in all members of a tuple.** -/
theorem KeepsSums.isSumOver_tuple {κ : ∀ l, E l ⟶ K} (h : KeepsSums P κ) (hP : HasStepTuples P)
    (hK : P.obj K = steps 1) (hκ : ∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l)) {p : ℕ} {S : 𝒳}
    {F : (Fin p → Λ) → 𝒳} (hS : P.obj S = steps p) (m : Fin p → (S ⟶ K))
    (hm : ∀ a, P.IsStronglyCocartesian (singleStep a) (m a)) (e : ∀ x a, F x ⟶ E (x a))
    (he : ∀ x a, P.IsStronglyCocartesian (singleStep a) (e x a)) (t : ∀ x, F x ⟶ S)
    (ht : ∀ x, P.IsHomLift (𝟙 (steps p)) (t x)) (htm : ∀ x a, t x ≫ m a = e x a ≫ κ (x a)) :
    IsSumOver P (steps p) t := by
  have hO : ∀ {j j' : WidePullbackShape Λ} (g : j ⟶ j'),
      P.IsHomLift (𝟙 (steps 1)) ((wideCospan K E κ).map g) := by
    have hE : ∀ l, P.obj (E l) = steps 1 := fun l => by
      have := hκ l
      exact IsHomLift.domain_eq P (𝟙 (steps 1)) (κ l)
    rintro _ _ (⟨_ | l⟩ | l)
    exacts [IsHomLift.id hK, IsHomLift.id (hE _), hκ l]
  obtain ⟨T, n, hTo, hn, hT, hTn⟩ := hP.exists_tupleFunctor (wideCospan K E κ) hO p
  obtain ⟨n₀, n₁, hn₀, hn₁, hnn⟩ : ∃ (n₀ : ∀ _ : Fin p, T.obj (fun _ => none) ⟶ K)
      (n₁ : ∀ x a, T.obj (summandAt x) ⟶ E (x a)),
      (∀ a, P.IsStronglyCocartesian (singleStep a) (n₀ a)) ∧
      (∀ x a, P.IsStronglyCocartesian (singleStep a) (n₁ x a)) ∧
      ∀ x (g : summandAt x ⟶ fun _ => none) a, T.map g ≫ n₀ a = n₁ x a ≫ κ (x a) :=
    ⟨n _, fun x => n _, hn _, fun x => hn _, fun x g a => by
      obtain e' : g a = Hom.term (x a) := Subsingleton.elim _ _
      exact (hTn g a).trans (congrArg (n _ a ≫ (wideCospan K E κ).map ·) e')⟩
  obtain ⟨α, hα, hαm⟩ := hP.exists_iso m n₀ hS (hTo _) hm hn₀
  choose β hβ hβe using fun x => hP.exists_iso (e x) (n₁ x)
    (IsHomLift.domain_eq P (𝟙 (steps p)) (t x)) (hTo _) (he x) (hn₁ x)
  have hid : ∀ {A B C : 𝒳} {X : FactorisationOperad.{w}} (g : steps.{w} p ⟶ X) (u : A ⟶ B)
      (v : B ⟶ C), P.IsHomLift (𝟙 (steps p)) u → P.IsHomLift g v → P.IsHomLift g (u ≫ v) :=
    fun {A B C X} g u v hu hv => Category.id_comp g ▸ (inferInstance : P.IsHomLift (𝟙 _ ≫ g) _)
  -- the maps of the summands
  have hc : ∀ x (g : summandAt x ⟶ fun _ => none), t x ≫ α.hom = (β x).hom ≫ T.map g := by
    intro x g
    refine (hP.existsUnique_lift n₀ (hTo _) hn₀ (𝟙 (steps p))
      (IsHomLift.domain_eq P (𝟙 (steps p)) (t x)) (fun a => t x ≫ m a) fun a => ?_).unique
        ⟨hid _ _ _ (ht x) hα, fun a => ?_⟩ ⟨hid _ _ _ (hβ x) (hT g), fun a => ?_⟩
    · exact (Category.id_comp (singleStep.{w} a)).symm ▸ hid _ _ _ (ht x) (hm a).toIsHomLift
    · rw [Category.assoc, hαm]
    · rw [Category.assoc, hnn, ← Category.assoc, hβe, htm]
  intro c D f hf hD φ hφ
  obtain ⟨ψ, ⟨hψ, hψc⟩, hψu⟩ := h.existsUnique_tuple hO hn hT hTn f hf hD
    (fun x => (β x).inv ≫ φ x) (fun x => hid _ _ _ inferInstance (hφ x)) fun _ => none
  refine ⟨α.hom ≫ ψ, ⟨hid _ _ _ hα hψ, fun x => ?_⟩, fun ψ' ⟨h₁, h₂⟩ => ?_⟩
  · have g : summandAt x ⟶ fun _ => none := fun a => Hom.term (x a)
    rw [← Category.assoc, hc x g, Category.assoc, hψc, Iso.hom_inv_id_assoc]
  · rw [← Iso.inv_comp_eq]
    refine hψu _ ⟨hid _ _ _ inferInstance h₁, fun x g => ?_⟩
    have := hc x g
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at this
    rw [← reassoc_of% this, h₂]

end SatakeTheory
