import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.CategoryTheory.Triangulated.CoyonedaSupport
import Canon.Lemmas.CategoryTheory.Triangulated.HomologicalColimit

/-!
# Flat objects of triangulated categories

Let `F` be a class of objects closed under sums.  An object `N` is flat at `K` if the maps from `K`
to `N` are the filtered colimit of the maps from `K` to the objects of `F` over `N`.  For modules
over a ring and finite free `F` this is Lazard's criterion.  The objects on whose shifts `N` is flat
form a triangulated subcategory closed under retracts, so they contain all compact objects as soon
as they contain compact generators.  Then the maps from a compact object to the value at `N` of an
exact functor which keeps coproducts are the colimit of those to the values at the objects of `F`.

## Main results

* `MainEquivalence.isTriangulated_flatObjects`: dévissage.
* `MainEquivalence.flatAt_of_coordinates`: flatness in terms of finite sums.
* `MainEquivalence.exists_comp_map_eq_of_flatObjects`,
  `MainEquivalence.exists_comp_map_eq_zero_of_flatObjects`: maps to values at flat objects.
* `MainEquivalence.exists_sum_comp_map_eq`, `MainEquivalence.exists_relations_of_sum_eq_zero`: the
  same in coordinates, base change along flat maps.
* `MainEquivalence.exists_comp_map_eq_of_generator`: lifting along a map of quotients.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
open scoped ZeroObject

noncomputable section

namespace MainEquivalence

variable {T : Type u} [Category.{v} T] [Preadditive T]

/-- Maps from `K` to `N` come from `F`, and those from objects of `F` which vanish on `K` do so at
an object of `F`. -/
def FlatAt (F : ObjectProperty T) (N K : T) : Prop :=
  (∀ f : K ⟶ N, ∃ E, F E ∧ ∃ (a : K ⟶ E) (c : E ⟶ N), a ≫ c = f) ∧
    ∀ E, F E → ∀ (a : K ⟶ E) (c : E ⟶ N), a ≫ c = 0 →
      ∃ E', F E' ∧ ∃ (b : E ⟶ E') (d : E' ⟶ N), b ≫ d = c ∧ a ≫ b = 0

variable {F : ObjectProperty T} {N K K' : T}

/-- Flatness passes to retracts. -/
theorem FlatAt.of_retract (h : FlatAt F N K) (r : Retract K' K) : FlatAt F N K' := by
  refine ⟨fun f => ?_, fun E hE a c hac => ?_⟩
  · obtain ⟨E, hE, a, c, h⟩ := h.1 (r.r ≫ f)
    exact ⟨E, hE, r.i ≫ a, c, by rw [Category.assoc, h, r.retract_assoc]⟩
  · obtain ⟨E', hE', b, d, hb, hab⟩ := h.2 E hE (r.r ≫ a) c
      (by rw [Category.assoc, hac, comp_zero])
    exact ⟨E', hE', b, d, hb, by
      rw [← r.retract_assoc a, Category.assoc, Category.assoc, ← Category.assoc r.r, hab,
        comp_zero]⟩

/-- Flatness passes to isomorphic objects. -/
theorem FlatAt.of_iso (h : FlatAt F N K) (e : K ≅ K') : FlatAt F N K' :=
  h.of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩

section Coordinates

/-- The objects with finitely many coordinates in `O`. -/
def finiteCoordinates (O : T) : ObjectProperty T := fun E =>
  ∃ (κ : Type) (_ : Fintype κ) (p : κ → (E ⟶ O)) (i : κ → (O ⟶ E)), ∑ j, p j ≫ i j = 𝟙 E

variable {O O' E E' : T}

/-- The zero object has no coordinates. -/
theorem finiteCoordinates_zero [HasZeroObject T] : finiteCoordinates O (0 : T) :=
  ⟨PEmpty, inferInstance, nofun, nofun, (isZero_zero T).eq_of_src _ _⟩

/-- Sums of objects with coordinates have coordinates. -/
theorem finiteCoordinates.biprod [HasBinaryBiproducts T] (h : finiteCoordinates O E)
    (h' : finiteCoordinates O E') : finiteCoordinates O (E ⊞ E') := by
  obtain ⟨κ, _, p, i, h⟩ := h
  obtain ⟨κ', _, p', i', h'⟩ := h'
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim (fun j => biprod.fst ≫ p j) (fun j => biprod.snd ≫ p' j),
    Sum.elim (fun j => i j ≫ biprod.inl) (fun j => i' j ≫ biprod.inr), ?_⟩
  rw [Fintype.sum_sum_type, ← biprod.total]
  simp only [Sum.elim_inl, Sum.elim_inr, Category.assoc, ← Preadditive.comp_sum]
  simp only [← Category.assoc _ _ biprod.inl, ← Category.assoc _ _ biprod.inr,
    ← Preadditive.sum_comp, h, h', Category.id_comp]

/-- Maps out of an object with coordinates lift as soon as those out of `O` do. -/
theorem finiteCoordinates.exists_comp_eq {ε : O ⟶ O'} (hε : ∀ f : O ⟶ O', ∃ g : O ⟶ O, g ≫ ε = f)
    (h : finiteCoordinates O E) (f : E ⟶ O') : ∃ g : E ⟶ O, g ≫ ε = f := by
  obtain ⟨κ, _, p, i, h⟩ := h
  choose g hg using fun j => hε (i j ≫ f)
  refine ⟨∑ j, p j ≫ g j, ?_⟩
  simp only [Preadditive.sum_comp, Category.assoc, hg]
  simp only [← Category.assoc _ _ f, ← Preadditive.sum_comp, h, Category.id_comp]

/-- **Flatness in coordinates.** -/
theorem flatAt_of_coordinates [HasFiniteBiproducts T] {K : T}
    (h₁ : ∀ f : K ⟶ N, ∃ (κ : Type) (_ : Fintype κ) (t : κ → (K ⟶ O)) (c : κ → (O ⟶ N)),
      ∑ i, t i ≫ c i = f)
    (h₂ : ∀ (κ : Type) [Fintype κ] (t : κ → (K ⟶ O)) (c : κ → (O ⟶ N)), ∑ i, t i ≫ c i = 0 →
      ∃ (μ : Type) (_ : Fintype μ) (A : κ → μ → (O ⟶ O)) (y : μ → (O ⟶ N)),
        (∀ i, ∑ j, A i j ≫ y j = c i) ∧ ∀ j, ∑ i, t i ≫ A i j = 0) :
    FlatAt (finiteCoordinates O) N K := by
  have hfree (κ : Type) [Fintype κ] : finiteCoordinates O (⨁ fun _ : κ => O) :=
    ⟨κ, inferInstance, fun j => biproduct.π (fun _ : κ => O) j,
      fun j => biproduct.ι (fun _ : κ => O) j, biproduct.total⟩
  refine ⟨fun f => ?_, fun E ⟨κ, _, p, i, h⟩ a c hac => ?_⟩
  · obtain ⟨κ, _, t, c, rfl⟩ := h₁ f
    exact ⟨_, hfree κ, biproduct.lift t, biproduct.desc c, biproduct.lift_desc⟩
  · obtain ⟨μ, _, A, y, hA, hy⟩ := h₂ κ (fun j => a ≫ p j) (fun j => i j ≫ c) (by
      simp only [Category.assoc, ← Preadditive.comp_sum]
      simp only [← Category.assoc _ _ c, ← Preadditive.sum_comp, h, Category.id_comp, hac])
    refine ⟨_, hfree μ, biproduct.lift fun j => ∑ l, p l ≫ A l j, biproduct.desc y, ?_, ?_⟩
    · rw [biproduct.lift_desc]
      simp only [Preadditive.sum_comp, Category.assoc]
      rw [Finset.sum_comm]
      simp only [← Preadditive.comp_sum, hA]
      simp only [← Category.assoc _ _ c, ← Preadditive.sum_comp, h, Category.id_comp]
    · refine biproduct.hom_ext _ _ fun j => ?_
      simp only [Category.assoc, biproduct.lift_π, zero_comp, Preadditive.comp_sum]
      simpa only [Category.assoc] using hy j

end Coordinates

variable [HasShift T ℤ] [HasZeroObject T] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T]

/-- Flatness passes to the middle term of a triangle. -/
theorem FlatAt.of_triangle (hF : ∀ E E', F E → F E' → F (E ⊞ E')) {S : Triangle T}
    (hS : S ∈ distTriang T) (h₁ : FlatAt F N S.obj₁) (h₃ : FlatAt F N S.obj₃)
    (h₁' : FlatAt F N (S.obj₁⟦(1 : ℤ)⟧)) (h₃' : FlatAt F N (S.obj₃⟦(-1 : ℤ)⟧)) :
    FlatAt F N S.obj₂ := by
  let d : S.obj₃⟦(-1 : ℤ)⟧ ⟶ S.obj₁ := S.invRotate.mor₁
  have hS' := inv_rot_of_distTriang _ hS
  have hd : d ≫ S.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ hS'
  refine ⟨fun f => ?_, fun E hE a c hac => ?_⟩
  · obtain ⟨E, hE, a, c, hac⟩ := h₁.1 (S.mor₁ ≫ f)
    obtain ⟨E', hE', b, c', rfl, hab⟩ := h₃'.2 E hE (d ≫ a) c (by
      rw [Category.assoc, hac, ← Category.assoc, hd, zero_comp])
    obtain ⟨a', ha'⟩ : ∃ a' : S.obj₂ ⟶ E', a ≫ b = S.mor₁ ≫ a' :=
      Triangle.yoneda_exact₂ _ hS' (a ≫ b) ((Category.assoc _ _ _).symm.trans hab)
    obtain ⟨g, hg⟩ : ∃ g : S.obj₃ ⟶ N, f - a' ≫ c' = S.mor₂ ≫ g :=
      Triangle.yoneda_exact₂ _ hS (f - a' ≫ c') (by
        rw [Preadditive.comp_sub, ← Category.assoc, ← ha', Category.assoc, hac, sub_self])
    obtain ⟨E'', hE'', a'', c'', rfl⟩ := h₃.1 g
    refine ⟨E' ⊞ E'', hF _ _ hE' hE'', biprod.lift a' (S.mor₂ ≫ a''), biprod.desc c' c'', ?_⟩
    rw [biprod.lift_desc, Category.assoc, ← hg, add_sub_cancel]
  · obtain ⟨E', hE', b, c', rfl, hab⟩ := h₁.2 E hE (S.mor₁ ≫ a) c (by
      rw [Category.assoc, hac, comp_zero])
    obtain ⟨a', ha'⟩ : ∃ a' : S.obj₃ ⟶ E', a ≫ b = S.mor₂ ≫ a' :=
      Triangle.yoneda_exact₂ _ hS (a ≫ b) ((Category.assoc _ _ _).symm.trans hab)
    obtain ⟨g, hg⟩ : ∃ g : S.obj₁⟦(1 : ℤ)⟧ ⟶ N, a' ≫ c' = S.mor₃ ≫ g :=
      Triangle.yoneda_exact₃ _ hS (a' ≫ c') (by
        rw [← Category.assoc, ← ha', Category.assoc, hac])
    obtain ⟨E₁, hE₁, p, q, rfl⟩ := h₁'.1 g
    obtain ⟨E₂, hE₂, b', c'', hb', hab'⟩ := h₃.2 (E' ⊞ E₁) (hF _ _ hE' hE₁)
      (biprod.lift a' (-(S.mor₃ ≫ p))) (biprod.desc c' q) (by
        rw [biprod.lift_desc, hg, Preadditive.neg_comp, Category.assoc, add_neg_cancel])
    refine ⟨E₂, hE₂, b ≫ biprod.inl ≫ b', c'', ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, hb', biprod.inl_desc]
    · have h0 : S.mor₂ ≫ biprod.lift a' (-(S.mor₃ ≫ p)) = a ≫ b ≫ biprod.inl := by
        refine biprod.hom_ext _ _ ?_ ?_
        · simp [ha']
        · simp [reassoc_of% (comp_distTriang_mor_zero₂₃ _ hS)]
      rw [← Category.assoc b, ← Category.assoc a, ← h0, Category.assoc, hab', comp_zero]

variable (F N) in
/-- The objects on all of whose shifts `N` is flat. -/
def flatObjects : ObjectProperty T := fun K => ∀ n : ℤ, FlatAt F N (K⟦n⟧)

instance : (flatObjects F N).IsStableUnderRetracts where
  of_retract r h n := (h n).of_retract (r.map (shiftFunctor T n))

instance : (flatObjects F N).IsStableUnderShift ℤ :=
  ⟨fun n => ⟨fun X h m => (h (n + m)).of_iso ((shiftFunctorAdd T n m).app X)⟩⟩

/-- The objects on which `N` is flat form a triangulated subcategory. -/
theorem isTriangulated_flatObjects (h₀ : F 0) (hF : ∀ E E', F E → F E' → F (E ⊞ E')) :
    (flatObjects F N).IsTriangulated :=
  have : (flatObjects F N).IsTriangulatedClosed₂ := .mk' fun S hS h₁ h₃ n =>
    FlatAt.of_triangle hF (Triangle.shift_distinguished S hS n) (h₁ n) (h₃ n)
      ((h₁ (n + 1)).of_iso ((shiftFunctorAdd T n 1).app S.obj₁))
      ((h₃ (n + (-1))).of_iso ((shiftFunctorAdd T n (-1)).app S.obj₃))
  { exists_zero := ⟨0, isZero_zero T, fun n => by
      have hz := (shiftFunctor T n).map_isZero (isZero_zero T)
      exact ⟨fun f => ⟨0, h₀, 0, 0, hz.eq_of_src _ _⟩, fun E hE a c _ =>
        ⟨E, hE, 𝟙 E, c, Category.id_comp c, hz.eq_of_src _ _⟩⟩⟩ }

variable [IsTriangulated T] [HasCoproducts.{w} T] [LocallySmall.{w} T] {ι : Type w} {G : ι → T}
  {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{w} D]

/-- Maps from a compact object to values of an exact functor which keeps coproducts are the colimit
of those to the values at compact objects. -/
theorem good_coyoneda_comp (hG : ∀ i, factorsFiniteSums.{w} T (G i))
    (hgen : ∀ X, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X) (H : T ⥤ D)
    [H.CommShift ℤ] [H.IsTriangulated] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H]
    {P : D} (hP : factorsFiniteSums.{w} D P) (X : T) :
    HomologicalColimit.Good (H ⋙ preadditiveCoyoneda.obj (Opposite.op P))
      (factorsFiniteSums.{w} T) X := by
  refine good_of_compact_generators _ _ (fun K hK J Y f => ?_) G hG hgen
    (fun J Y x => exists_eq_sum_coyoneda_comp hP H Y x) X
  obtain ⟨s, hs⟩ := hK Y f
  refine ⟨s, hs.symm.trans ?_⟩
  rw [sigmaRestrict, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun _ _ => (Category.assoc _ _ _).symm

section

variable (h₀ : F 0) (hF : ∀ E E', F E → F E' → F (E ⊞ E')) (hG : ∀ i, factorsFiniteSums.{w} T (G i))
  (hgen : ∀ X, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
  (hN : ∀ i, flatObjects F N (G i)) (H : T ⥤ D) [H.CommShift ℤ] [H.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H] {P : D} (hP : factorsFiniteSums.{w} D P)

include h₀ hF hG hgen hN hP

/-- **Maps to the value at a flat object come from the class.** -/
theorem exists_comp_map_eq_of_flatObjects (x : P ⟶ H.obj N) :
    ∃ E, F E ∧ ∃ (c : E ⟶ N) (m : P ⟶ H.obj E), m ≫ H.map c = x := by
  obtain ⟨K, g, z, hK, hz⟩ : ∃ (K : T) (g : K ⟶ N) (z : P ⟶ H.obj K), factorsFiniteSums.{w} T K ∧
      z ≫ H.map g = x := (good_coyoneda_comp hG hgen H hP N).1 x
  have := isTriangulated_flatObjects (N := N) h₀ hF
  obtain ⟨E, hE, a, c, h⟩ := ((prop_of_factorsFiniteSums G (flatObjects F N) hG hN hgen hK
    0).of_iso ((shiftFunctorZero T ℤ).app K)).1 g
  exact ⟨E, hE, c, z ≫ H.map a, by rw [Category.assoc, ← H.map_comp, h, hz]⟩

/-- **Relations at the value at a flat object come from the class.** -/
theorem exists_comp_map_eq_zero_of_flatObjects {E : T} (hE : factorsFiniteSums.{w} T E)
    (m : P ⟶ H.obj E) (c : E ⟶ N) (h : m ≫ H.map c = 0) :
    ∃ E', F E' ∧ ∃ (b : E ⟶ E') (d : E' ⟶ N), b ≫ d = c ∧ m ≫ H.map b = 0 := by
  obtain ⟨K, s, u, hK, rfl, hs⟩ := (good_coyoneda_comp hG hgen H hP N).2 E c m hE h
  have hs' : m ≫ H.map s = 0 := hs
  have := isTriangulated_flatObjects (N := N) h₀ hF
  obtain ⟨E', hE', a, d, rfl⟩ := ((prop_of_factorsFiniteSums G (flatObjects F N) hG hN hgen hK
    0).of_iso ((shiftFunctorZero T ℤ).app K)).1 u
  exact ⟨E', hE', s ≫ a, d, Category.assoc _ _ _, by
    rw [H.map_comp, ← Category.assoc, hs', zero_comp]⟩

/-- **Maps lift to a free object** when its cover is seen at a flat object. -/
theorem exists_comp_map_eq_of_factor {O O' : T} (ρ : N ⟶ O') {ε : O ⟶ O'}
    (hε : ∀ E, F E → ∀ f : E ⟶ O', ∃ g : E ⟶ O, g ≫ ε = f) (x : P ⟶ H.obj N) :
    ∃ m : P ⟶ H.obj O, m ≫ H.map ε = x ≫ H.map ρ := by
  obtain ⟨E, hE, c, m, rfl⟩ := exists_comp_map_eq_of_flatObjects h₀ hF hG hgen hN H hP x
  obtain ⟨g, hg⟩ := hε E hE (c ≫ ρ)
  exact ⟨m ≫ H.map g, by rw [Category.assoc, ← H.map_comp, hg, H.map_comp, Category.assoc]⟩

end

section

variable {O O' : T} (hO : factorsFiniteSums.{w} T O)
  (hgen : ∀ X, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ X), f = 0) → IsZero X)
  (hN : flatObjects (finiteCoordinates O) N O) (H : T ⥤ D) [H.CommShift ℤ] [H.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H] {P : D} (hP : factorsFiniteSums.{w} D P)

include hO hgen hN hP

/-- **Maps lift along `ε` when its target is covered by a flat object.**  Let `O` be a compact
generator on which `N` is flat, `ρ : N ⟶ O'` a map and `ε : O ⟶ O'` one through which all maps
`O ⟶ O'` factor.  Then maps from compact objects to values which come from `N` come from `O`. -/
theorem exists_comp_map_eq_of_generator (ρ : N ⟶ O') {ε : O ⟶ O'}
    (hε : ∀ f : O ⟶ O', ∃ g : O ⟶ O, g ≫ ε = f) (x : P ⟶ H.obj N) :
    ∃ m : P ⟶ H.obj O, m ≫ H.map ε = x ≫ H.map ρ :=
  exists_comp_map_eq_of_factor (G := fun _ : PUnit => O) finiteCoordinates_zero
    (fun _ _ h h' => h.biprod h') (fun _ => hO) (fun X hX => hgen X (hX ⟨⟩)) (fun _ => hN) H hP ρ
    (fun _ hE => hE.exists_comp_eq hε) x

/-- **Maps to the value at a flat object are finite sums** of maps to the value at the generator
followed by maps to the flat object. -/
theorem exists_sum_comp_map_eq (x : P ⟶ H.obj N) :
    ∃ (κ : Type) (_ : Fintype κ) (m : κ → (P ⟶ H.obj O)) (c : κ → (O ⟶ N)),
      ∑ i, m i ≫ H.map (c i) = x := by
  obtain ⟨E, ⟨κ, _, p, i, h⟩, c, m, rfl⟩ := exists_comp_map_eq_of_flatObjects
    (G := fun _ : PUnit => O) finiteCoordinates_zero (fun _ _ h h' => h.biprod h') (fun _ => hO)
    (fun X hX => hgen X (hX ⟨⟩)) (fun _ => hN) H hP x
  refine ⟨κ, inferInstance, fun j => m ≫ H.map (p j), fun j => i j ≫ c, ?_⟩
  simp only [Category.assoc, ← H.map_comp, ← Preadditive.comp_sum, ← H.map_sum]
  simp only [← Category.assoc _ _ c, ← Preadditive.sum_comp, h, Category.id_comp]

/-- **Relations between these sums come from the generator.** -/
theorem exists_relations_of_sum_eq_zero {κ : Type} [Fintype κ] (m : κ → (P ⟶ H.obj O))
    (c : κ → (O ⟶ N)) (h : ∑ i, m i ≫ H.map (c i) = 0) :
    ∃ (μ : Type) (_ : Fintype μ) (A : κ → μ → (O ⟶ O)) (y : μ → (O ⟶ N)),
      (∀ i, ∑ j, A i j ≫ y j = c i) ∧ ∀ j, ∑ i, m i ≫ H.map (A i j) = 0 := by
  have hE : factorsFiniteSums.{w} T (⨁ fun _ : κ => O) := fun J Y _ f => by
    classical
    choose s hs using fun i => hO Y (biproduct.ι (fun _ : κ => O) i ≫ f)
    refine ⟨Finset.univ.biUnion s, biproduct.hom_ext' _ _ fun i => ?_⟩
    rw [← Category.assoc]
    exact comp_sigmaRestrict_mono Y (Finset.subset_biUnion_of_mem s (Finset.mem_univ i)) (hs i)
  obtain ⟨E', ⟨μ, _, p, i, hi⟩, b, d, hb, hm⟩ := exists_comp_map_eq_zero_of_flatObjects
    (G := fun _ : PUnit => O) finiteCoordinates_zero (fun _ _ h h' => h.biprod h') (fun _ => hO)
    (fun X hX => hgen X (hX ⟨⟩)) (fun _ => hN) H hP hE
    (∑ i, m i ≫ H.map (biproduct.ι (fun _ : κ => O) i)) (biproduct.desc c) (by
      simpa only [Preadditive.sum_comp, Category.assoc, ← H.map_comp, biproduct.ι_desc] using h)
  refine ⟨μ, inferInstance, fun l j => biproduct.ι (fun _ : κ => O) l ≫ b ≫ p j,
    fun j => i j ≫ d, fun l => ?_, fun j => ?_⟩
  · simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc _ _ d, ← Preadditive.sum_comp, hi, Category.id_comp, hb,
      biproduct.ι_desc]
  · have h := congrArg (· ≫ H.map (p j)) hm
    simpa only [Preadditive.sum_comp, Category.assoc, ← H.map_comp, zero_comp] using h

end

end MainEquivalence

end
