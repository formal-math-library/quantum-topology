import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.KilledTower
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.MonoidalPowers

/-!
# Internal homomorphisms that lift along a functor

Let `N` be a functor with values in a closed symmetric monoidal category and `K` an object of this
category.  Internal homomorphisms from `K` lift along `N` for a family of objects if the maps from
these objects to the internal homomorphisms with values of `N` are those to the values of `N` on a
functor with a left adjoint, naturally in the target.  For a tensor power suppose that the
permutations of its factors lift as well.  The lifts need not satisfy the relations between
permutations, so they give no symmetric or exterior powers in the source of `N`.  Instead of the
image of an average the fibre of a telescope is used.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.HomLift`: functors that lift internal homomorphisms, with
  `SatakeTheory.CoarseFunctor.HomLift.extend` for summands of the members of the family.
* `SatakeTheory.CoarseFunctor.HomLift.LiftsPerm.exists_surjective`: maps that are surjective on the
  maps from a symmetric or an exterior power.
-/

universe w v v' u u'

open CategoryTheory Limits MonoidalCategory BraidRep Pretriangulated Triangulated CompactLocalizing

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Triangulated

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

omit [IsTriangulated C] in
/-- There are no maps from `W` to the third object of a distinguished triangle if the first map of
the triangle is surjective on the maps from `W` and injective on those from its desuspension. -/
theorem eq_zero_of_comp_mor₁ {T : Triangle C} (hT : T ∈ distTriang C) {W : C}
    (h₁ : ∀ g : W ⟶ T.obj₂, ∃ g', g' ≫ T.mor₁ = g)
    (h₂ : ∀ g : W⟦(-1 : ℤ)⟧ ⟶ T.obj₁, g ≫ T.mor₁ = 0 → g = 0) (k : W ⟶ T.obj₃) : k = 0 := by
  obtain ⟨g, hg⟩ := (shiftFunctor C (1 : ℤ)).map_surjective
    ((shiftNegShift W (1 : ℤ)).hom ≫ k ≫ T.mor₃)
  have h : g = 0 := h₂ g ((shiftFunctor C (1 : ℤ)).map_injective (by
    rw [Functor.map_comp, hg, Category.assoc, Category.assoc, comp_distTriang_mor_zero₃₁ _ hT,
      comp_zero, comp_zero, Functor.map_zero]))
  rw [h, Functor.map_zero] at hg
  obtain ⟨g', rfl⟩ := T.coyoneda_exact₃ hT k
    ((cancel_epi (shiftNegShift W (1 : ℤ)).hom).1 (hg.symm.trans comp_zero.symm))
  obtain ⟨g'', rfl⟩ := h₁ g'
  rw [Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero]

variable [HasCoproducts.{w} C]

/-- **The telescope of an endomorphism.**  If the cone of an endomorphism has a triangulated
property that is closed under countable coproducts, then so has the fibre of some map that factors
through the endomorphism. -/
theorem exists_distinguished_of_trW (Q : ObjectProperty C) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] [Q.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))] {Y : C}
    (f : Y ⟶ Y) (hf : Q.trW f) : ∃ (L T : C) (i : L ⟶ Y) (j : Y ⟶ T) (δ : T ⟶ L⟦(1 : ℤ)⟧),
      Triangle.mk i (f ≫ j) δ ∈ distTriang C ∧ Q L := by
  let φ : ℕ → (Y ⟶ Y) := fun n => Nat.rec (𝟙 Y) (fun _ g => g ≫ f) n
  have hφ (n : ℕ) : Q.trW (φ n) := by
    induction n with
    | zero => exact MorphismProperty.id_mem _ _
    | succ n ih => exact MorphismProperty.comp_mem _ _ _ ih hf
  let u : (∐ fun _ : ULift.{w} ℕ => Y) ⟶ ∐ fun _ : ULift.{w} ℕ => Y :=
    Limits.Sigma.map fun n => φ n.down
  have hu : Q.trW u := trW_sigmaMap Q _ fun n => hφ n.down
  have hcomm : (oneSubShift.{w} (fun _ => Y) fun _ => 𝟙 Y) ≫ u =
      u ≫ oneSubShift.{w} (fun _ => Y) fun _ => f := by
    refine Sigma.hom_ext _ _ fun ⟨n⟩ => ?_
    simp only [u, oneSubShift, Sigma.ι_desc_assoc, Preadditive.sub_comp, Category.id_comp,
      Sigma.ι_map, Sigma.ι_map_assoc, Sigma.ι_desc, Preadditive.comp_sub]
    rw [← Category.assoc]
  obtain ⟨δ, hY⟩ := exists_triangle_oneSubShift_const.{w} Y
  obtain ⟨T, a, δ', hT⟩ := distinguished_cocone_triangle (oneSubShift.{w} (fun _ => Y) fun _ => f)
  obtain ⟨c, hc, hc', -⟩ : ∃ (c : Y ⟶ T) (_ : Q.trW c),
      (Sigma.desc fun _ => 𝟙 Y) ≫ c = u ≫ a ∧ δ ≫ u⟦(1 : ℤ)⟧' = c ≫ δ' :=
    MorphismProperty.compatible_with_triangulation _ _ hY hT u u hu hu hcomm
  let ι (n : ℕ) : Y ⟶ ∐ fun _ : ULift.{w} ℕ => Y := Sigma.ι (fun _ : ULift.{w} ℕ => Y) ⟨n⟩
  have h₀ : c = ι 0 ≫ a := by
    rw [← Category.id_comp c, ← Sigma.ι_desc (fun _ : ULift.{w} ℕ => 𝟙 Y) ⟨0⟩, Category.assoc, hc',
      ← Category.assoc, Sigma.ι_map]
    exact congrArg (· ≫ a) (Category.id_comp _)
  have h₁ : oneSubShift.{w} (fun _ => Y) (fun _ => f) ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have h₂ : c = f ≫ ι 1 ≫ a := by
    rw [h₀, ← sub_eq_zero, ← Category.assoc f, ← Preadditive.sub_comp]
    refine (congrArg (· ≫ a) (ι_oneSubShift (fun _ => Y) (fun _ => f) 0).symm).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg _ h₁).trans comp_zero)
  obtain ⟨L, i, δ'', hL⟩ := distinguished_cocone_triangle₁ c
  exact ⟨L, T, i, ι 1 ≫ a, δ'', h₂ ▸ hL, (Q.trW_iff_of_distinguished' _ hL).1 hc⟩

end Triangulated

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

/-- Internal homomorphisms from `K` lift along `N` for maps from the members of a family: on the
values of `N` such maps to the internal homomorphisms are those to the values of a functor with a
left adjoint.  Only naturality in the target is asked for. -/
structure HomLift {J : Type*} (P : J → D) (N : C ⥤ D) (K : D) where
  /-- The left adjoint. -/
  left : C ⥤ C
  /-- The functor that lifts internal homomorphisms. -/
  right : C ⥤ C
  adj : left ⊣ right
  /-- The maps from a member of the family. -/
  homEquiv (j : J) (X : C) : (P j ⟶ N.obj (right.obj X)) ≃ (K ⊗ P j ⟶ N.obj X)
  homEquiv_comp (j : J) {X Y : C} (f : X ⟶ Y) (g : P j ⟶ N.obj (right.obj X)) :
    homEquiv j Y (g ≫ N.map (right.map f)) = homEquiv j X g ≫ N.map f

namespace HomLift

variable {J : Type*} {P : J → D} {N : C ⥤ D} {K : D} (H : HomLift P N K) (j : J)

section Additive

variable [Preadditive C] [HasBinaryBiproducts C] [Preadditive D] [N.Additive] {X : C}

theorem homEquiv_add (g g' : P j ⟶ N.obj (H.right.obj X)) :
    H.homEquiv j X (g + g') = H.homEquiv j X g + H.homEquiv j X g' := by
  have := H.adj.isRightAdjoint
  have : H.right.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isRightAdjoint _
  let m := g ≫ N.map (H.right.map (biprod.inl : X ⟶ X ⊞ X)) +
    g' ≫ N.map (H.right.map (biprod.inr : X ⟶ X ⊞ X))
  have h₁ : H.homEquiv j _ m ≫ N.map biprod.fst = H.homEquiv j X g := by
    rw [← H.homEquiv_comp]
    congr 1
    simp [m, ← Functor.map_comp]
  have h₂ : H.homEquiv j _ m ≫ N.map biprod.snd = H.homEquiv j X g' := by
    rw [← H.homEquiv_comp]
    congr 1
    simp [m, ← Functor.map_comp]
  have h₃ : H.homEquiv j _ m ≫ N.map (biprod.fst + biprod.snd) = H.homEquiv j X (g + g') := by
    rw [← H.homEquiv_comp]
    congr 1
    simp [m, ← Functor.map_comp]
  rw [← h₃, N.map_add, Preadditive.comp_add, h₁, h₂]

/-- The maps from a member of the family, as an additive equivalence. -/
def homAddEquiv (X : C) : (P j ⟶ N.obj (H.right.obj X)) ≃+ (K ⊗ P j ⟶ N.obj X) :=
  { H.homEquiv j X with map_add' := H.homEquiv_add j }

end Additive

/-- The bijections are natural along an endomorphism of a member of the family. -/
def NaturalAlong (w : P j ⟶ P j) : Prop :=
  ∀ (X : C) (g : P j ⟶ N.obj (H.right.obj X)),
    H.homEquiv j X (w ≫ g) = K ◁ w ≫ H.homEquiv j X g

/-- The lifts also classify the maps from summands of members of the family, if they are natural
along the projections to the summands. -/
def extend {J' : Type*} {P' : J' → D} {φ : J' → J} (r : ∀ j, Retract (P' j) (P (φ j)))
    (hr : ∀ j, H.NaturalAlong (φ j) ((r j).r ≫ (r j).i)) : HomLift P' N K where
  left := H.left
  right := H.right
  adj := H.adj
  homEquiv j X :=
    { toFun g := K ◁ (r j).i ≫ H.homEquiv (φ j) X ((r j).r ≫ g)
      invFun f := (r j).i ≫ (H.homEquiv (φ j) X).symm (K ◁ (r j).r ≫ f)
      left_inv g := by
        dsimp only
        rw [← whiskerLeft_comp_assoc, ← hr, Equiv.symm_apply_apply]
        simp
      right_inv f := by
        have h := hr j X ((H.homEquiv (φ j) X).symm (K ◁ (r j).r ≫ f))
        rw [Equiv.apply_symm_apply, Category.assoc] at h
        dsimp only
        rw [h, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
        simp }
  homEquiv_comp j X Y f g := by
    change K ◁ _ ≫ H.homEquiv _ Y _ = (K ◁ _ ≫ H.homEquiv _ X _) ≫ N.map f
    rw [Category.assoc, ← H.homEquiv_comp, Category.assoc]

variable {H} in
theorem NaturalAlong.extend {J' : Type*} {P' : J' → D} {φ : J' → J}
    {r : ∀ j, Retract (P' j) (P (φ j))} (hr : ∀ j, H.NaturalAlong (φ j) ((r j).r ≫ (r j).i))
    {j : J'} {w : P' j ⟶ P' j} (h : H.NaturalAlong (φ j) ((r j).r ≫ w ≫ (r j).i)) :
    (H.extend r hr).NaturalAlong j w := fun X g => by
  have h₁ : ((r j).r ≫ w ≫ (r j).i) ≫ (r j).r ≫ g = (r j).r ≫ w ≫ g := by simp
  have h₂ := (congrArg (H.homEquiv _ X) h₁).symm.trans (h X ((r j).r ≫ g))
  refine (congrArg (K ◁ (r j).i ≫ ·) h₂).trans ?_
  rw [← whiskerLeft_comp_assoc, Retract.retract_assoc, whiskerLeft_comp_assoc]
  rfl

variable (P N K) in
/-- Internal homomorphisms from the tensor power of order `0`. -/
def zero : HomLift P N (tensorPow K 0) where
  left := 𝟭 C
  right := 𝟭 C
  adj := Adjunction.id
  homEquiv _ _ := (λ_ _).symm.homFromEquiv
  homEquiv_comp _ _ _ _ _ := (Category.assoc ..).symm

theorem naturalAlong_zero (w : P j ⟶ P j) : (zero P N K).NaturalAlong j w := fun _ g =>
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (leftUnitor_naturality w).symm).trans
    (Category.assoc _ _ _))

variable [SymmetricCategory D] {n : ℕ}

/-- The permutations of the factors of a tensor power lift. -/
def LiftsPerm (H : HomLift P N (tensorPow K n)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (X : C), ∃ β : H.right.obj X ⟶ H.right.obj X,
    ∀ j (g : P j ⟶ N.obj (H.right.obj X)),
      H.homEquiv j X (g ≫ N.map β) = (permPow K n σ).hom ▷ P j ≫ H.homEquiv j X g

theorem liftsPerm_zero : (zero P N K).LiftsPerm := fun σ X => ⟨𝟙 _, fun _ g => by
  rw [Subsingleton.elim σ 1, map_one]
  exact (congrArg _ ((congrArg (g ≫ ·) (N.map_id X)).trans (Category.comp_id g))).trans
    ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm⟩

theorem LiftsPerm.extend {H : HomLift P N (tensorPow K n)} (h : H.LiftsPerm) {J' : Type*}
    {P' : J' → D} {φ : J' → J} (r : ∀ j, Retract (P' j) (P (φ j)))
    (hr : ∀ j, H.NaturalAlong (φ j) ((r j).r ≫ (r j).i)) : (H.extend r hr).LiftsPerm := by
  intro σ X
  obtain ⟨β, hβ⟩ := h σ X
  refine ⟨β, fun j g => ?_⟩
  exact (congrArg (tensorPow K n ◁ _ ≫ ·) ((congrArg (H.homEquiv _ X)
    (Category.assoc _ _ _).symm).trans (hβ _ _))).trans (whisker_exchange_assoc _ _ _)

variable [Preadditive D] [Linear ℚ D] [MonoidalPreadditive D] [Preadditive C]
  [HasBinaryBiproducts C] [N.Additive]

section Powers

variable {W A : J → D} {m : J → ℕ} (H : HomLift (fun j => W j ⊗ tensorPow (A j) (m j)) N K)

variable {j} in
/-- Lifts that are natural along the permutations of the factors of a tensor power are natural along
their average. -/
theorem naturalAlong_average (χ : ℤˣ →* ℤˣ)
    (h : ∀ σ, H.NaturalAlong j (W j ◁ (permPow (A j) (m j) σ).hom)) :
    H.NaturalAlong j (W j ◁ average χ (A j) (m j)) := fun X g => by
  have h₁ (F : D ⥤ D) [F.Additive] {Y : D} (f : F.obj (tensorPow (A j) (m j)) ⟶ Y) :
      F.map (average χ (A j) (m j)) ≫ f = ((m j).factorial : ℚ)⁻¹ • ∑ σ,
        ((χ (Equiv.Perm.sign σ) : ℤˣ) : ℤ) • (F.map (permPow (A j) (m j) σ).hom ≫ f) := by
    simp only [average, F.map_smul, F.map_sum, Linear.smul_comp, Preadditive.sum_comp]
  refine (congrArg (H.homAddEquiv j X) (h₁ (tensorLeft (W j)) g)).trans (Eq.trans ?_
    (h₁ (tensorLeft (W j) ⋙ tensorLeft K) _).symm)
  rw [map_inv_natCast_smul (H.homAddEquiv j X) ℚ ℚ, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  rw [map_zsmul]
  exact congrArg _ (h σ X g)

variable [IsIdempotentComplete D]

/-- The lifts also classify the maps from the products with symmetric and exterior powers, if they
are natural along the permutations of the factors. -/
def extendPow (h : ∀ j σ, H.NaturalAlong j (W j ◁ (permPow (A j) (m j) σ).hom)) :
    HomLift (fun j : (ℤˣ →* ℤˣ) × J => W j.2 ⊗ charPow j.1 (A j.2) (m j.2)) N K :=
  H.extend (φ := Prod.snd) (fun j =>
    { i := W j.2 ◁ charPow.ι ..
      r := W j.2 ◁ charPow.π ..
      retract := by rw [← whiskerLeft_comp, charPow.ι_π, whiskerLeft_id] }) fun j => by
    rw [← whiskerLeft_comp, charPow.π_ι]
    exact H.naturalAlong_average j.1 (h j.2)

end Powers

/-- The average of the permutations of the factors lifts up to a number. -/
theorem LiftsPerm.exists_average {H : HomLift P N (tensorPow K n)} (h : H.LiftsPerm)
    (χ : ℤˣ →* ℤˣ) (X : C) : ∃ f : H.right.obj X ⟶ H.right.obj X, ∀ j
      (g : P j ⟶ N.obj (H.right.obj X)), H.homEquiv j X (g ≫ N.map f) =
        (n.factorial : ℚ) • (average χ K n ▷ P j ≫ H.homEquiv j X g) := by
  choose β hβ using fun σ => h σ X
  refine ⟨∑ σ, ((χ (Equiv.Perm.sign σ) : ℤˣ) : ℤ) • β σ, fun j g => ?_⟩
  have h₁ : (n.factorial : ℚ) • average χ K n =
      ∑ σ, ((χ (Equiv.Perm.sign σ) : ℤˣ) : ℤ) • (permPow K n σ).hom := by
    rw [average, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_smul]
  have h₂ : (n.factorial : ℚ) • (average χ K n ▷ P j ≫ H.homEquiv j X g) =
      (tensorRight (P j)).map ((n.factorial : ℚ) • average χ K n) ≫ H.homEquiv j X g := by
    rw [Functor.map_smul, Linear.smul_comp]
    rfl
  rw [h₂, h₁, N.map_sum, Preadditive.comp_sum, (tensorRight (P j)).map_sum, Preadditive.sum_comp]
  refine (map_sum (H.homAddEquiv j X) _ _).trans (Finset.sum_congr rfl fun σ _ => ?_)
  rw [N.map_zsmul, Preadditive.comp_zsmul, map_zsmul, Functor.map_zsmul, Preadditive.zsmul_comp]
  exact congrArg _ (hβ σ j g)

variable [IsIdempotentComplete D] {χ : ℤˣ →* ℤˣ} {X : C} [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{w} C] [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [N.CommShift ℤ] [N.IsTriangulated]
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) N]

/-- **Powers without averages.**  Let internal homomorphisms from a tensor power of `K` and the
permutations of its factors lift for maps from the members of a family.  Then every object is the
target of a map that is surjective on the maps from products of the symmetric or the exterior power
with the members.  If there are no maps from the products with some of the members, then there are
no maps from these members to the source. -/
theorem LiftsPerm.exists_surjective {H : HomLift P N (tensorPow K n)} (h : H.LiftsPerm)
    (Q : ObjectProperty D) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    [Q.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))] {V : Set J}
    (hV : ∀ j ∈ V, ∃ j' ∈ V, Nonempty ((P j)⟦(-1 : ℤ)⟧ ≅ P j'))
    (hQV : ∀ Y, Q Y ↔ ∀ j ∈ V, ∀ f : P j ⟶ Y, f = 0)
    (hQ : ∀ Y, Q (N.obj Y) → Q (N.obj (H.left.obj Y)))
    (hX : ∀ j ∈ V, ∀ f : charPow χ K n ⊗ P j ⟶ N.obj X, f = 0) :
    ∃ (Z : C) (c : Z ⟶ X), Q (N.obj Z) ∧
      ∀ j, ∀ f : charPow χ K n ⊗ P j ⟶ N.obj X, ∃ g, g ≫ N.map c = f := by
  obtain ⟨f, hf⟩ := h.exists_average χ X
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  let u : H.right.obj X ⟶ H.right.obj X := (n.factorial : ℤ) • 𝟙 _ - f
  have hu (j) (g : P j ⟶ N.obj (H.right.obj X)) : H.homEquiv j X (g ≫ N.map u) =
      (n.factorial : ℚ) • (H.homEquiv j X g - average χ K n ▷ P j ≫ H.homEquiv j X g) := by
    rw [smul_sub, ← hf, N.map_sub, N.map_zsmul, N.map_id, Preadditive.comp_sub,
      Preadditive.comp_zsmul, Category.comp_id]
    refine (map_sub (H.homAddEquiv j X) _ _).trans (congrArg (· - _) ?_)
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
    rfl
  have h₁ {j} (hj : j ∈ V) (g : P j ⟶ N.obj (H.right.obj X)) :
      g ≫ N.map u = (n.factorial : ℚ) • g := by
    refine (H.homAddEquiv j X).injective ((hu j g).trans ?_)
    have h₀ := hX j hj (charPow.ι χ K n ▷ P j ≫ H.homEquiv j X g)
    rw [← charPow.π_ι, comp_whiskerRight, Category.assoc, h₀, comp_zero, sub_zero]
    exact (map_ratCast_smul (H.homAddEquiv j X) ℚ ℚ n.factorial g).symm
  obtain ⟨Y, q, δ, hT⟩ := distinguished_cocone_triangle u
  have h₂ : Q (N.obj Y) := (hQV _).2 fun j hj k => eq_zero_of_comp_mor₁ (N.map_distinguished _ hT)
    (fun g => ⟨(n.factorial : ℚ)⁻¹ • g, (h₁ hj _).trans (smul_inv_smul₀ hn g)⟩) (fun g hg => by
      obtain ⟨j', hj', ⟨e⟩⟩ := hV j hj
      have h₃ : e.inv ≫ g = 0 := (smul_eq_zero_iff_right hn).1 ((h₁ hj' _).symm.trans
        ((Category.assoc ..).trans ((congrArg _ hg).trans comp_zero)))
      exact (cancel_epi e.inv).1 (h₃.trans comp_zero.symm)) k
  obtain ⟨L, T, i, j, δ', hL, hQL⟩ := exists_distinguished_of_trW.{w} (Q.inverseImage N) u
    (ObjectProperty.trW.mk _ hT h₂)
  let c : H.left.obj L ⟶ X := (H.adj.homEquiv _ _).symm i
  have hc : H.adj.unit.app L ≫ H.right.map c = i :=
    (H.adj.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ _)
  refine ⟨_, c, hQ L hQL, fun l f => ?_⟩
  obtain ⟨g, hg⟩ := (H.homEquiv l X).surjective (charPow.π χ K n ▷ P l ≫ f)
  have h₃ : g ≫ N.map u = 0 := by
    refine (H.homAddEquiv l X).injective ((hu l g).trans ?_)
    rw [map_zero, hg, ← comp_whiskerRight_assoc, ← charPow.π_ι, Category.assoc, charPow.ι_π,
      Category.comp_id, sub_self, smul_zero]
  obtain ⟨v, hv⟩ : ∃ v : P l ⟶ N.obj L, g = v ≫ N.map i := by
    refine Triangle.coyoneda_exact₂ _ (N.map_distinguished _ hL) g ?_
    change g ≫ N.map (u ≫ j) = 0
    rw [N.map_comp, ← Category.assoc, h₃, zero_comp]
  refine ⟨charPow.ι χ K n ▷ P l ≫ H.homEquiv l _ (v ≫ N.map (H.adj.unit.app L)), ?_⟩
  rw [Category.assoc, ← H.homEquiv_comp, Category.assoc, ← N.map_comp, hc, ← hv, hg,
    ← comp_whiskerRight_assoc, charPow.ι_π, id_whiskerRight, Category.id_comp]

end HomLift

end SatakeTheory.CoarseFunctor

end
