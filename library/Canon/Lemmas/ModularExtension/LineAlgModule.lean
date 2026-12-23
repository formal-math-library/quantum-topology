/-
Graded vector spaces in the matrix model: modules over the algebra `δ_1 ⊕ δ_x` are free.
-/
import Canon.Lemmas.ModularExtension.SVecSquare
import Canon.TensorCat.LocalModule

/-!
# Local modules over the algebra `δ_1 ⊕ δ_x` of graded vector spaces are free

Let `x` be an element with `x * x = 1` of an abelian group `G`, in a category `Vec_G^(ω,c)`
of graded vector spaces with trivial associator, and let `A = δ_1 ⊕ δ_x` be the algebra
`TensorCat.VecG.lineAlg` with the unit `lineAlgOne` and the multiplication `lineAlgMul`.  A
module over `A` is an object with an involution that shifts degrees by `x`; so it is the
free module on its part in any set of degrees that meets each coset `{g, g x}` once.

* `TensorCat.VecG.mat_act_false`, `TensorCat.VecG.mat_act_xor`: the unit law and the
  associativity law of a module, on matrix entries.
* `TensorCat.VecG.pairing_deg_eq_one`: locality says that the degrees of a local module have
  trivial double braiding with `x`.
* `TensorCat.VecG.freeToMod`, `TensorCat.VecG.modToFree`: the maps between the free module on
  the part of a local module in a set of degrees and the module itself, inverse to each other
  when the set meets each coset once.
* `TensorCat.VecG.exists_isIso_pushforward_whiskerRight_comp_act`,
  `TensorCat.VecG.existsUnique_pushforward_map_comp_unit`: for a subgroup that meets each coset
  `{g, g x}` once, every local module is free on an object coming from the subgroup, and every
  morphism from such an object to the free module on another is, for a unique morphism `f` of
  the subgroup's category, the image of `f` followed by the unit of the algebra: the form in
  which the free module functor on that subgroup is seen to be an equivalence onto the local
  modules.
-/

universe u v v₁

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace TensorCat

namespace VecG

open groupCohomology

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {ζ : mulAbelianCocycles₃ G kˣ}
  {x : G} [MonObj (lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x)]

section Action

variable (N : LocalMod (lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x))

/-- The unit law of a module over `δ_1 ⊕ δ_x`, on matrix entries: the basis vector of degree
`1` acts as the identity. -/
theorem mat_act_false (hω : ∀ a b c, ζ.1.1 a b c = 1)
    (hη : η[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] = lineAlgOne x)
    (i j : N.X.ι) : mat N.act (i, false) j = if i = j then 1 else 0 := by
  have h : mat (N.X ◁ η[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] ≫ N.act)
      ((i, PUnit.unit) : N.X.ι × PUnit) j =
      mat (ρ_ N.X).hom ((i, PUnit.unit) : N.X.ι × PUnit) j := by rw [N.act_one]
  rw [mat_rightUnitor_hom, mat_comp_apply] at h
  change ∑ q : N.X.ι × Bool, _ = _ at h
  rw [Finset.sum_eq_single ((i, false) : N.X.ι × Bool)] at h
  · rw [mat_whiskerLeft, hη, mat_lineAlgOne, if_pos rfl, if_pos rfl, one_mul] at h
    rw [h]
    have h1 : ((mulAbelianCocycles₃.toCocycle ζ).1 (N.X.deg i) 1 1 : k) = 1 := by
      rw [mulAbelianCocycles₃.toCocycle_apply, hω, Units.val_one]
    exact if_congr Iff.rfl h1 rfl
  · rintro ⟨i', b⟩ _ hne
    rw [mat_whiskerLeft, hη, mat_lineAlgOne]
    by_cases h1 : i = i'
    · subst h1
      cases b
      · exact absurd rfl hne
      · simp
    · simp [h1]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- The associativity law of a module over `δ_1 ⊕ δ_x`, on matrix entries. -/
theorem mat_act_xor (hω : ∀ a b c, ζ.1.1 a b c = 1) (hx : x * x = 1)
    (hμ : μ[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] = lineAlgMul x hx)
    (i j : N.X.ι) (b c : Bool) :
    mat N.act (i, xor b c) j = ∑ l, mat N.act (i, b) l * mat N.act (l, c) j := by
  have h : mat (N.X ◁ μ[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] ≫ N.act)
      ((i, (b, c)) : N.X.ι × Bool × Bool) j =
      mat ((α_ N.X (lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x)
        (lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x)).inv ≫
        N.act ▷ lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x ≫ N.act)
      ((i, (b, c)) : N.X.ι × Bool × Bool) j := by rw [N.act_mul]
  rw [mat_associator_inv_comp, mat_comp_apply, mat_comp_apply] at h
  simp only [mulAbelianCocycles₃.toCocycle_apply, hω, inv_one, Units.val_one,
    _root_.one_mul] at h
  change ∑ q : N.X.ι × Bool, _ = ∑ q : N.X.ι × Bool, _ at h
  rw [Finset.sum_eq_single ((i, xor b c) : N.X.ι × Bool), Fintype.sum_prod_type] at h
  · rw [mat_whiskerLeft, hμ, mat_lineAlgMul, if_pos rfl, if_pos rfl, _root_.one_mul] at h
    rw [h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_bool, mat_whiskerRight, mat_whiskerRight]
    cases c <;> simp
  · rintro ⟨i', e⟩ _ hne
    rw [mat_whiskerLeft, hμ, mat_lineAlgMul]
    by_cases h1 : i = i'
    · subst h1
      by_cases h2 : xor b c = e
      · subst h2
        exact absurd rfl hne
      · simp [h2]
    · simp [h1]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- The action of the basis vector of degree `x` is an involution, on matrix entries. -/
theorem sum_mat_act_true_mul (hω : ∀ a b c, ζ.1.1 a b c = 1) (hx : x * x = 1)
    (hη : η[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] = lineAlgOne x)
    (hμ : μ[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] = lineAlgMul x hx)
    (i j : N.X.ι) :
    ∑ l, mat N.act (i, true) l * mat N.act (l, true) j = if i = j then 1 else 0 := by
  rw [← mat_act_xor N hω hx hμ i j true true]
  exact mat_act_false N hω hη i j

/-- A non-zero entry of the action joins basis vectors whose degrees differ by the degree of
the basis vector of the algebra. -/
theorem deg_mul_eq_of_mat_act_ne_zero {i j : N.X.ι} {b : Bool} (h : mat N.act (i, b) j ≠ 0) :
    N.X.deg i * (bif b then x else 1) = N.X.deg j :=
  deg_eq_of_mat_ne_zero N.act h

/-- Every basis vector is moved by the basis vector of degree `x` of the algebra. -/
theorem exists_mat_act_true_ne_zero (hω : ∀ a b c, ζ.1.1 a b c = 1) (hx : x * x = 1)
    (hη : η[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] = lineAlgOne x)
    (hμ : μ[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] = lineAlgMul x hx)
    (i : N.X.ι) : ∃ l, mat N.act (i, true) l ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have h := sum_mat_act_true_mul N hω hx hη hμ i i
  rw [if_pos rfl, Finset.sum_eq_zero (fun l _ => by rw [hcon l, zero_mul])] at h
  exact zero_ne_one h

/-- Locality of a module over `δ_1 ⊕ δ_x`: the degrees of its basis vectors have trivial
double braiding with `x`. -/
theorem pairing_deg_eq_one (hω : ∀ a b c, ζ.1.1 a b c = 1) (hx : x * x = 1)
    (hη : η[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] = lineAlgOne x)
    (hμ : μ[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] = lineAlgMul x hx)
    (i : N.X.ι) : ζ.1.2 (N.X.deg i) x * ζ.1.2 x (N.X.deg i) = 1 := by
  obtain ⟨l, hl⟩ := exists_mat_act_true_ne_zero N hω hx hη hμ i
  have h : mat (((β_ N.X (lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x)).hom ≫
      (β_ (lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x) N.X).hom) ≫ N.act)
      ((i, true) : N.X.ι × Bool) l = mat N.act ((i, true) : N.X.ι × Bool) l := by
    rw [Category.assoc, N.act_local]
  rw [double_braiding_eq, mat_mono_comp] at h
  have h2 : ((ζ.1.2 (N.X.deg i) x * ζ.1.2 x (N.X.deg i) : kˣ) : k) = 1 :=
    mul_right_cancel₀ hl (h.trans (_root_.one_mul _).symm)
  exact Units.ext h2

end Action


section Restrict

variable {ω : mulCocycles₃ G kˣ}

/-- The part of an object in the degrees satisfying `s`. -/
abbrev degPart (X : VecG k ω) (s : G → Prop) [DecidablePred s] : VecG k ω :=
  Obj.of k ω {i : X.ι // s (X.deg i)} fun i => X.deg i.1

/-- The inclusion of the part of an object in the degrees satisfying `s`. -/
def degPartι (X : VecG k ω) (s : G → Prop) [DecidablePred s] : degPart X s ⟶ X :=
  ofMat (fun i j => if i.1 = j then 1 else 0) (fun i j h => if_neg fun hij => h (by
    subst hij
    rfl))

theorem mat_degPartι (X : VecG k ω) (s : G → Prop) [DecidablePred s]
    (i : {i : X.ι // s (X.deg i)}) (j : X.ι) :
    mat (degPartι X s) i j = if i.1 = j then 1 else 0 := rfl

end Restrict

section Free

variable (N : LocalMod (lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x))
  (s : G → Prop) [DecidablePred s]

/-- The module map from the free module on the part of `N` in the degrees satisfying `s`
to `N`, as a morphism of the underlying objects. -/
def freeToMod : degPart N.X s ⊗ lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x ⟶ N.X :=
  degPartι N.X s ▷ lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x ≫ N.act

theorem mat_freeToMod (p : {i : N.X.ι // s (N.X.deg i)} × Bool) (j : N.X.ι) :
    mat (freeToMod N s) p j = mat N.act (p.1.1, p.2) j := by
  unfold freeToMod
  rw [mat_comp_apply]
  change ∑ q : N.X.ι × Bool, _ = _
  rw [Finset.sum_eq_single ((p.1.1, p.2) : N.X.ι × Bool)]
  · rw [mat_whiskerRight, if_pos rfl, mat_degPartι, if_pos rfl, _root_.one_mul]
  · rintro ⟨i', b⟩ _ hne
    rw [mat_whiskerRight, mat_degPartι]
    by_cases h1 : p.2 = b
    · by_cases h2 : p.1.1 = i'
      · exact absurd (Prod.ext h2 h1) (Ne.symm hne)
      · simp [h2]
    · simp [h1]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- The inverse of `freeToMod`, as a morphism of the underlying objects. -/
def modToFree (hx : x * x = 1) :
    N.X ⟶ degPart N.X s ⊗ lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x :=
  ofMat (fun j (p : {i : N.X.ι // s (N.X.deg i)} × Bool) => mat N.act (j, p.2) p.1.1)
    (fun j p h => by
      by_contra hne
      apply h
      have h1 := deg_mul_eq_of_mat_act_ne_zero N hne
      obtain ⟨i, b⟩ := p
      change N.X.deg j = N.X.deg i.1 * (bif b then x else 1)
      rw [← h1, mul_assoc]
      cases b
      · exact (mul_one _).symm.trans (congrArg _ (mul_one 1).symm)
      · exact (mul_one _).symm.trans (congrArg _ hx.symm))

theorem mat_modToFree (hx : x * x = 1) (j : N.X.ι) (p : {i : N.X.ι // s (N.X.deg i)} × Bool) :
    mat (modToFree N s hx) j p = mat N.act (j, p.2) p.1.1 := rfl

variable (hω : ∀ a b c, ζ.1.1 a b c = 1) (hx : x * x = 1)
  (hη : η[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] = lineAlgOne x)
  (hμ : μ[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] = lineAlgMul x hx)

include hω hη hμ in
theorem freeToMod_comp_modToFree (hs : ∀ g, s g → ¬ s (g * x)) :
    freeToMod N s ≫ modToFree N s hx = 𝟙 _ := by
  apply hom_ext
  rintro ⟨i, b⟩ ⟨i', b'⟩
  rw [mat_comp_apply]
  simp only [mat_freeToMod, mat_modToFree]
  rw [← mat_act_xor N hω hx hμ, mat_id_apply]
  by_cases hb : b = b'
  · subst hb
    rw [Bool.xor_self, mat_act_false N hω hη]
    by_cases hi : i = i'
    · subst hi
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (fun h => hi (Subtype.ext h)), if_neg (fun h => hi (Prod.ext_iff.1 h).1)]
  · have hxor : xor b b' = true := by
      cases b <;> cases b' <;> simp_all
    rw [hxor, if_neg (fun h => hb (Prod.ext_iff.1 h).2)]
    by_contra hne
    have h1 := deg_mul_eq_of_mat_act_ne_zero N hne
    exact hs _ i.2 (h1 ▸ i'.2)

include hω hη hμ in
theorem modToFree_comp_freeToMod (hs : ∀ g, s (g * x) ↔ ¬ s g) :
    modToFree N s hx ≫ freeToMod N s = 𝟙 _ := by
  apply hom_ext
  intro j j'
  rw [mat_comp_apply]
  change ∑ p : {i : N.X.ι // s (N.X.deg i)} × Bool, _ = _
  simp only [mat_freeToMod, mat_modToFree]
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool, mat_id_apply]
  have h1 : ∑ i : {i : N.X.ι // s (N.X.deg i)}, mat N.act (j, true) i.1 *
      mat N.act (i.1, true) j' = if s (N.X.deg j) then 0 else if j = j' then 1 else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun i => s (N.X.deg i)) (by simp)
      (fun i => mat N.act (j, true) i * mat N.act (i, true) j'), Finset.sum_filter]
    by_cases hj : s (N.X.deg j)
    · rw [if_pos hj]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : s (N.X.deg i)
      · rw [if_pos hi]
        have h0 : mat N.act (j, true) i = 0 := by
          by_contra hne
          have h2 := deg_mul_eq_of_mat_act_ne_zero N hne
          exact (hs (N.X.deg j)).1 (h2 ▸ hi) hj
        rw [h0, zero_mul]
      · rw [if_neg hi]
    · rw [if_neg hj, ← sum_mat_act_true_mul N hω hx hη hμ j j']
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : s (N.X.deg i)
      · rw [if_pos hi]
      · rw [if_neg hi]
        have h0 : mat N.act (j, true) i = 0 := by
          by_contra hne
          have h2 := deg_mul_eq_of_mat_act_ne_zero N hne
          exact hi (h2 ▸ (hs (N.X.deg j)).2 hj)
        rw [h0, zero_mul]
  have h2 : ∑ i : {i : N.X.ι // s (N.X.deg i)}, mat N.act (j, false) i.1 *
      mat N.act (i.1, false) j' = if s (N.X.deg j) then if j = j' then 1 else 0 else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun i => s (N.X.deg i)) (by simp)
      (fun i => mat N.act (j, false) i * mat N.act (i, false) j'), Finset.sum_filter]
    simp only [mat_act_false N hω hη]
    by_cases hj : s (N.X.deg j)
    · rw [if_pos hj, Finset.sum_eq_single j]
      · rw [if_pos hj, if_pos rfl, _root_.one_mul]
      · intro i _ hij
        rw [if_neg (Ne.symm hij), zero_mul, ite_self]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : s (N.X.deg i)
      · rw [if_pos hi, if_neg (fun h : j = i => hj (h ▸ hi)), zero_mul]
      · rw [if_neg hi]
  rw [h1, h2]
  by_cases hj : s (N.X.deg j)
  · rw [if_pos hj, if_pos hj, zero_add]
  · rw [if_neg hj, if_neg hj, add_zero]

end Free

section Pushforward

variable {H : Type v₁} [Group H] {ωH : mulCocycles₃ H kˣ}
  (φ : CocycleHom ωH (mulAbelianCocycles₃.toCocycle ζ))

/-- **Local modules over `δ_1 ⊕ δ_x` are free on objects of a complementary subgroup.** Let
`φ : H → G` be a homomorphism compatible with the cocycles whose range meets each coset
`{g, g x}` once. For every local module `N` over `δ_1 ⊕ δ_x` there are an object `c` of
`Vec_H` and a morphism `g` from its image in `Vec_G` to `N` such that the module map
`φ(c) ⊗ (δ_1 ⊕ δ_x) ⟶ N` induced by `g` is an isomorphism. -/
theorem exists_isIso_pushforward_whiskerRight_comp_act
    (hω : ∀ a b c, ζ.1.1 a b c = 1) (hx : x * x = 1)
    (hη : η[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] = lineAlgOne x)
    (hμ : μ[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] = lineAlgMul x hx)
    (hs : ∀ g, g * x ∈ Set.range φ.toMonoidHom ↔ g ∉ Set.range φ.toMonoidHom)
    (N : LocalMod (lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x)) :
    ∃ (c : VecG k ωH) (g : (pushforward φ).obj c ⟶ N.X),
      IsIso (g ▷ lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x ≫ N.act) := by
  classical
  let s : G → Prop := fun g => g ∈ Set.range φ.toMonoidHom
  have hmem : ∀ i : (degPart N.X s).ι, (degPart N.X s).deg i ∈ Set.range φ.toMonoidHom :=
    fun i => i.2
  let e : (pushforward φ).obj (Obj.of k ωH (degPart N.X s).ι fun i => (hmem i).choose) ≅
      degPart N.X s :=
    monoIso (Equiv.refl _) (degPreserving_pushChoose φ (degPart N.X s) hmem) (fun _ => 1)
  have hiso : IsIso (freeToMod N s) :=
    ⟨modToFree N s hx, freeToMod_comp_modToFree N s hω hx hη hμ fun g hg h => (hs g).1 h hg,
      modToFree_comp_freeToMod N s hω hx hη hμ hs⟩
  refine ⟨_, e.hom ≫ degPartι N.X s, ?_⟩
  rw [comp_whiskerRight, Category.assoc]
  exact IsIso.comp_isIso' inferInstance hiso

/-- **Morphisms into a free module over `δ_1 ⊕ δ_x`.** Let `φ : H → G` be an injective
homomorphism compatible with the cocycles such that no `φ(h) x` lies in its range. Every
morphism from the image of an object `X` of `Vec_H` to `φ(Y) ⊗ (δ_1 ⊕ δ_x)` is, for a unique
`f : X ⟶ Y`, the image of `f` followed by the unit of the algebra. -/
theorem existsUnique_pushforward_map_comp_unit
    (hω : ∀ a b c, ζ.1.1 a b c = 1)
    (hη : η[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] = lineAlgOne x)
    (hφ : Function.Injective φ.toMonoidHom)
    (hs : ∀ h : H, φ.toMonoidHom h * x ∉ Set.range φ.toMonoidHom)
    (X Y : VecG k ωH)
    (g : (pushforward φ).obj X ⟶
      (pushforward φ).obj Y ⊗ lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x) :
    ∃! f : X ⟶ Y, (pushforward φ).map f ≫ (ρ_ ((pushforward φ).obj Y)).inv ≫
      (pushforward φ).obj Y ◁ η[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] = g := by
  change pushObj (mulAbelianCocycles₃.toCocycle ζ) φ.toMonoidHom X ⟶
    pushObj (mulAbelianCocycles₃.toCocycle ζ) φ.toMonoidHom Y ⊗
      lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x at g
  change ∃! f : X ⟶ Y, pushMap (mulAbelianCocycles₃.toCocycle ζ) φ.toMonoidHom f ≫
    (ρ_ (pushObj (mulAbelianCocycles₃.toCocycle ζ) φ.toMonoidHom Y)).inv ≫
    pushObj (mulAbelianCocycles₃.toCocycle ζ) φ.toMonoidHom Y ◁
      η[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x] = g
  have hent : ∀ (f : X ⟶ Y) (i : X.ι) (j : Y.ι) (b : Bool),
      mat (pushMap (mulAbelianCocycles₃.toCocycle ζ) φ.toMonoidHom f ≫
        (ρ_ (pushObj (mulAbelianCocycles₃.toCocycle ζ) φ.toMonoidHom Y)).inv ≫
        pushObj (mulAbelianCocycles₃.toCocycle ζ) φ.toMonoidHom Y ◁
          η[lineAlg (k := k) (mulAbelianCocycles₃.toCocycle ζ) x])
        i ((j, b) : Y.ι × Bool) = if b = false then mat f i j else 0 := by
    intro f i j b
    rw [mat_comp_apply]
    change ∑ j' : Y.ι, _ = _
    rw [Finset.sum_eq_single j]
    · rw [mat_rightUnitor_inv_comp, mat_whiskerLeft, if_pos rfl, hη, mat_lineAlgOne]
      simp only [mulAbelianCocycles₃.toCocycle_apply, hω, inv_one, Units.val_one,
        _root_.one_mul]
      rw [mat_pushMap]
      split_ifs <;> simp
    · intro j' _ hne
      rw [mat_rightUnitor_inv_comp, mat_whiskerLeft, if_neg hne, mul_zero, mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  refine ⟨ofMat (fun i j => mat g i ((j, false) : Y.ι × Bool)) (fun i j h => ?_), ?_, ?_⟩
  · by_contra hne
    apply h
    have h1 := deg_eq_of_mat_ne_zero g hne
    change φ.toMonoidHom (X.deg i) = φ.toMonoidHom (Y.deg j) * 1 at h1
    rw [mul_one] at h1
    exact hφ h1
  · apply hom_ext
    rintro i ⟨j, b⟩
    rw [hent]
    cases b
    · rw [if_pos rfl]
      rfl
    · rw [if_neg (by decide)]
      by_contra hne
      have h1 := deg_eq_of_mat_ne_zero g (Ne.symm hne)
      change φ.toMonoidHom (X.deg i) = φ.toMonoidHom (Y.deg j) * x at h1
      exact hs (Y.deg j) ⟨X.deg i, h1⟩
  · intro f' hf'
    apply hom_ext
    intro i j
    have h1 := hent f' i j false
    rw [hf', if_pos rfl] at h1
    exact h1.symm

end Pushforward

end VecG

end TensorCat
