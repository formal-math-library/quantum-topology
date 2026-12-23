import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CoprimePair
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyRetraction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairInvariance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapSquares

/-!
# The multiplication of a family at a root away from the origin

Where the root is invertible a graph of the torsor is a lattice `L` at the origin beside a jet
`η` at the root, and its product with a lattice `M` is the sum of `L` and `η M`: the inverse image
along `(L, η, M) ↦ (L, η M)` of the sum of lattices.

## Main results

* `LanglandsSatake.rootSlice_familyMult`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Polynomial

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local simp] prod.lift_fst prod.lift_snd prod.lift_fst_assoc prod.lift_snd_assoc

/-- The equation below for maps of a category with products; `s` are the maps to a terminal
object. -/
private theorem map_slice_mult {C : Type*} [Category* C] [HasBinaryProducts C]
    {K P Q A J G L R M : C} (s : ∀ X : C, X ⟶ K) (hs : ∀ {X Y : C} (f : X ⟶ Y), f ≫ s Y = s X)
    {p : K ⟶ P} {b : P ⟶ Q} {q : K ⟶ Q} (hq : p ≫ b = q) {x₁ : A ⨯ J ⟶ (A ⨯ J) ⨯ P}
    (hx₁ : x₁ = prod.lift (𝟙 _) (s _ ≫ p)) {x₂ : R ⟶ R ⨯ Q} (hx₂ : x₂ = prod.lift (𝟙 _) (s _ ≫ q))
    {x₃ : A ⨯ L ⟶ (A ⨯ L) ⨯ P} (hx₃ : x₃ = prod.lift (𝟙 _) (s _ ≫ p)) {g : G ⟶ L}
    {e : (A ⨯ J) ⨯ P ⟶ R ⨯ P} {r : A ⨯ J ⟶ R} (hr : r = x₁ ≫ e ≫ prod.fst)
    {m : (R ⨯ Q) ⨯ G ⟶ M ⨯ Q} {m₁ : (R ⨯ L) ⨯ Q ⟶ (M ⨯ M) ⨯ Q}
    (hm : m = prod.lift (prod.lift (prod.fst ≫ prod.fst) (prod.snd ≫ g)) (prod.fst ≫ prod.snd) ≫
      m₁ ≫ prod.map prod.snd (𝟙 _))
    {u₁ : (R ⨯ L) ⨯ P ⟶ (R ⨯ L) ⨯ Q} (hu₁ : u₁ = prod.map (𝟙 _) b)
    {u₂ : (M ⨯ M) ⨯ P ⟶ (M ⨯ M) ⨯ Q} (hu₂ : u₂ = prod.map (𝟙 _) b)
    {m₂ : (R ⨯ L) ⨯ P ⟶ (M ⨯ M) ⨯ P} (hm₁ : u₁ ≫ m₁ = m₂ ≫ u₂)
    {c : ((A ⨯ J) ⨯ L) ⨯ P ⟶ (R ⨯ L) ⨯ P}
    (hc : c = prod.lift (prod.lift (prod.lift (prod.fst ≫ prod.fst) prod.snd ≫ e ≫ prod.fst)
      (prod.fst ≫ prod.snd)) prod.snd)
    {t : (A ⨯ J) ⨯ L ⟶ (A ⨯ J) ⨯ L} {i : (A ⨯ L) ⨯ P ⟶ (M ⨯ M) ⨯ P}
    (hm₂ : c ≫ m₂ = prod.map t (𝟙 _) ≫ prod.map (prod.map prod.fst (𝟙 _)) (𝟙 _) ≫ i)
    {n : (A ⨯ L) ⨯ P ⟶ M ⨯ P} {i₁ : (A ⨯ L) ⨯ P ⟶ M}
    (hi : i = prod.lift (prod.lift i₁ (n ≫ prod.fst)) prod.snd) (ht : t ≫ prod.fst = prod.fst)
    {V : C} {v : J ⟶ V} {w : V ⨯ L ⟶ L} {J' : C} (hJ : J = J') {j : J' ⨯ L ⟶ L}
    (hj : j ≍ (prod.map v (𝟙 _) ≫ w : J ⨯ L ⟶ L))
    (ht' : t ≫ prod.snd = prod.lift (prod.fst ≫ prod.snd ≫ v) prod.snd ≫ w)
    {z : (A ⨯ J) ⨯ G ⟶ A ⨯ L} (hz : z ≍ (prod.lift (prod.fst ≫ prod.fst)
      (prod.lift (prod.fst ≫ prod.snd) (prod.snd ≫ g) ≫ j) : (A ⨯ J') ⨯ G ⟶ A ⨯ L)) :
    prod.map (r ≫ x₂) (𝟙 G) ≫ m ≫ prod.fst = z ≫ x₃ ≫ n ≫ prod.fst := by
  subst hJ
  obtain rfl := eq_of_heq hz
  obtain rfl := eq_of_heq hj
  have h : ∀ {X Y : C} (f : X ⟶ Y) {Z : C} (x : K ⟶ Z), f ≫ s Y ≫ x = s X ≫ x := fun f _ x => by
    rw [← Category.assoc, hs]
  subst hq hx₁ hx₂ hx₃ hr hm hu₁ hu₂ hi
  have h₁ : prod.map ((prod.lift (𝟙 _) (s _ ≫ p) ≫ e ≫ prod.fst) ≫ prod.lift (𝟙 _) (s _ ≫ p ≫ b))
        (𝟙 G) ≫ prod.lift (prod.lift (prod.fst ≫ prod.fst) (prod.snd ≫ g)) (prod.fst ≫ prod.snd) =
      prod.map (𝟙 (A ⨯ J)) g ≫ prod.lift (𝟙 _) (s _ ≫ p) ≫ c ≫ prod.map (𝟙 _) b := by
    subst hc
    refine Limits.prod.hom_ext (Limits.prod.hom_ext ?_ ?_) ?_
    · simp only [Category.assoc, prod.lift_fst, prod.lift_fst_assoc, prod.map_fst_assoc,
        prod.map_fst, Category.comp_id, Category.id_comp, prod.comp_lift_assoc, prod.lift_snd,
        prod.comp_lift, h]
    · simp [h]
    · simp [h]
  have h₂ : prod.map (𝟙 (M ⨯ M)) b ≫ prod.map prod.snd (𝟙 _) ≫ prod.fst =
      (prod.fst : (M ⨯ M) ⨯ P ⟶ M ⨯ M) ≫ prod.snd := by simp
  have h₃ : prod.map (𝟙 (A ⨯ J)) g ≫ t ≫ prod.map prod.fst (𝟙 L) =
      prod.lift (prod.fst ≫ prod.fst)
        (prod.lift (prod.fst ≫ prod.snd) (prod.snd ≫ g) ≫ prod.map v (𝟙 _) ≫ w) := by
    refine Limits.prod.hom_ext ?_ ?_
    · simp [reassoc_of% ht]
    · rw [Category.assoc, Category.assoc, prod.map_snd, Category.comp_id, ht', prod.lift_snd,
        prod.comp_lift_assoc, prod.map_fst_assoc, prod.map_snd, Category.id_comp,
        prod.lift_map_assoc, Category.comp_id, Category.assoc]
  have h₄ : ∀ {X Y : C} (f : X ⟶ Y), prod.lift (𝟙 X) (s X ≫ p) ≫ prod.map f (𝟙 P) =
      f ≫ prod.lift (𝟙 Y) (s Y ≫ p) := fun f => by simp [h]
  simp only [Category.assoc] at h₁ ⊢
  rw [reassoc_of% h₁, reassoc_of% hm₁, h₂, reassoc_of% hm₂, prod.lift_fst_assoc, prod.lift_snd,
    reassoc_of% h₄, reassoc_of% h₄, reassoc_of% h₃]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R')
  {N a : ℕ} [Algebra.Smooth k (JetAlgebra k H (2 * a))] {s : R} (hs : IsUnit (φ s)) {r q : R'[X]}
  (hq : IsRootMultiplier N a (φ s) r q) (ψ : R' →ₐ[k] k)

/-- **The multiplication at a root away from the origin**: a lattice moved by the jet, added to
the lattice at the origin. -/
theorem rootSlice_familyMult :
    prod.map (rootSlice ρ hs hq ψ ≫ rationalSlice (ψ.comp φ) _) (𝟙 (graphAmbient ρ 0 a)) ≫
        familyMult ρ a (N + a) s ≫ prod.fst =
      prod.lift (prod.fst ≫ prod.fst)
          (prod.lift (prod.fst ≫ prod.snd) (prod.snd ≫ graphLattice ρ 0 a) ≫ jetAction ρ a) ≫
        rationalSlice ψ _ ≫ familySumAmbient ρ (slotRootSplit ρ N a (N + a) (φ s) r q)
          (fun j => (exists_inverse_slotRootSplit ρ hs hq rfl j).imp fun _ e => e.1) ≫
          prod.fst := by
  have : Nontrivial R' := ψ.toRingHom.domain_nontrivial
  have : Nontrivial R := (ψ.comp φ).toRingHom.domain_nontrivial
  have hc : baseMap k ψ ≫ baseMap k φ = baseMap k (ψ.comp φ) := by
    refine Over.OverMorphism.ext ?_
    simp only [baseMap, Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  exact map_slice_mult (x₁ := rationalSlice ψ _) (u₁ := parameterChange φ _)
    (u₂ := parameterChange φ _) (c := coprimeTorsor ρ rfl hs hq)
    (i := coprimeInclusion ρ rfl hs r q hq) (J' := parameterSpace (JetAlgebra k H (2 * a)))
    (j := jetAction ρ a)
    toBaseOver comp_toBaseOver hc rfl rfl rfl (e := rootGraph ρ rfl hs hq) rfl
    (familyMult_eq ρ a (N + a) s ((X - C s) ^ a : R[X]) ((monic_X_sub_C s).pow a)
      (natDegree_rootPow s a))
    rfl rfl (parameterChange_familyRootPair φ ρ (N + a) s (f := ((X - C s) ^ a : R[X]))
      (f' := ((X - C (φ s)) ^ a : R'[X])) ((monic_X_sub_C s).pow a)
      (natDegree_rootPow s a) ((monic_X_sub_C (φ s)).pow a) (natDegree_rootPow (φ s) a) (by simp))
    rfl (coprimeTorsor_familyRootPair ρ (rfl : N + a = N + a) hs hq) rfl (prod.lift_fst _ _)
    rfl (heq_of_eq (jetActMap_hom ρ).symm) (shearHom_jet_snd prod.snd) HEq.rfl

end SatakePackage.LanglandsSatake

end
