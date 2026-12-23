/-
Products with the top corners at a move of circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.BlockProducts

/-!
# The homology at a move

In the model of a short step or of a handleslide with signs the product with the first top corner is
a map from the homology of the old circles to that of the new ones, in each degree.  The product
with the second top corner leads back up to a bijection and a sign.  So the products of the first
triple are perfect when the new circles have a free top.

## Main definitions

* `RefinedNotions.SignedNaturality.SignRule.IsMoveModel`: the model of a move, for generic paths.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.IsLawful.isPerfect_of_corners`: free tops and products.
-/

open Set HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality (HasProductDegree)
open FloerTheory.AbsoluteGrading (PointedDegree)
open FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

section Matrix

variable {R G G₁ G₂ G' : Type*} [CommRing R]

/-- Products with a basis vector in the second factor. -/
theorem productMap_flip_single [Finite G₁] [Finite G'] (c : G₁ → G₂ → G' → R) (y : G₂) :
    (productMap c).flip (Finsupp.single y 1) = matrixMap fun x v => c x y v := by
  refine LinearMap.ext fun s => Finsupp.ext fun v => ?_
  rw [LinearMap.flip_apply, productMap_apply, matrixMap_apply]
  exact finsum_congr fun x => by rw [matrixMap_single_apply, one_mul]

/-- An injective map whose entries respect two sets of basis vectors. -/
theorem mem_supported_of_matrixMap [Finite G] [Finite G'] {c : G → G' → R}
    (hc : Function.Injective (matrixMap c)) {A : Set G} {A' : Set G'}
    (hA : ∀ x v, c x v ≠ 0 → (x ∈ A ↔ v ∈ A')) {s : G →₀ R}
    (hs : matrixMap c s ∈ Finsupp.supported R R A') : s ∈ Finsupp.supported R R A := by
  classical
  have hf : ∀ x, s.filter (· ∉ A) x = if x ∉ A then s x else 0 := Finsupp.filter_apply _ _
  have h0 : s.filter (· ∉ A) = 0 := by
    refine hc (Finsupp.ext fun v => ?_)
    rw [map_zero, Finsupp.zero_apply]
    by_cases hv : v ∈ A'
    · rw [matrixMap_apply]
      refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
      by_cases hx : x ∈ A
      · rw [hf, if_neg (not_not.2 hx), zero_mul]
      · exact mul_eq_zero_of_right _ (by_contra fun hne => hx ((hA x v hne).2 hv))
    · refine Eq.trans ?_ ((Finsupp.mem_supported' _ _).1 hs v hv)
      rw [matrixMap_apply, matrixMap_apply]
      refine finsum_congr fun x => ?_
      by_cases hx : x ∈ A
      · have : c x v = 0 := by_contra fun hne => hv ((hA x v hne).1 hx)
        rw [this, mul_zero, mul_zero]
      · rw [hf, if_pos hx]
  refine (Finsupp.mem_supported' _ _).2 fun x hx => ?_
  exact (if_pos hx).symm.trans ((hf x).symm.trans (DFunLike.congr_fun h0 x))

end Matrix

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Q : MultiDiagram 4} {m : Fin Q.k} {σ : SignRule Q.Surface Q.d}
  {Δ : MultiAnalyticData Q}
  {O : Set (EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d))}
  {θ : Q.Generator 1 2} {θ' : Q.Generator 2 3} {θ'' : Q.Generator 1 3}

/-- The model of a short step or of a handleslide with signs.  The paths of `O` are near the
complex structure, and `θ`, `θ'`, `θ''` are the top corners of the three translate pairs. -/
structure SignRule.IsMoveModel (σ : SignRule Q.Surface Q.d) (m : Fin Q.k) (Δ : MultiAnalyticData Q)
    (O : Set (EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d)))
    (θ : Q.Generator 1 2) (θ' : Q.Generator 2 3) (θ'' : Q.Generator 1 3) : Prop where
  /-- The paths of `O` are near the complex structure. -/
  nhds : O ∈ _root_.nhds (complexStructurePath (SymmetricProductSpace Q.Surface Q.d))
  /-- The first top corner is a cycle. -/
  cycle₁₂ : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J => ∀ x, σ.discs m J θ x = 0
  /-- The second top corner is a cycle. -/
  cycle₂₃ : (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun J => ∀ x, σ.discs m J θ' x = 0
  /-- The third top corner is a cycle. -/
  cycle₁₃ : (Δ.pairData 1 3 (by decide)).HoldsForGenericPath fun J => ∀ x, σ.discs m J θ'' x = 0
  /-- The product of the first two top corners is the third one. -/
  product : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
    (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
    ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 1) (range ∘ Q.curve 2) (range ∘ Q.curve 3)
        Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
      ∃ K, P K ∧ IsUnit (σ.triangles m K θ θ' θ'') ∧ ∀ v ≠ θ'', σ.triangles m K θ θ' v = 0
  /-- The triangles through the third top corner. -/
  small : ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
    (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 0 3 (by decide)).IsPath J₃ →
    ∀ P, HoldsForGenericTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3)
        Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
      ∃ K, P K ∧ HasUnitDiagonal fun (x : Q.Generator 0 1) (v : Q.Generator 0 3) =>
        σ.triangles m K x θ'' v

/-- Regular paths and families near the complex structure with the properties of the model. -/
theorem SignRule.IsMoveModel.exists_paths (M : σ.IsMoveModel m Δ O θ θ' θ'') :
    ∃ (J : Fin 4 → Fin 4 → Q.PathOn) (K₁ K₂ K₃ K₄ : Q.FamilyOn),
      (∀ i j (h : i < j), Δ.IsRegularPath 3 i j h.ne (J i j)) ∧
      Δ.IsRegularFamily 3 J 0 1 2 K₁ ∧ Δ.IsRegularFamily 3 J 0 2 3 K₂ ∧
      Δ.IsRegularFamily 3 J 1 2 3 K₃ ∧ Δ.IsRegularFamily 3 J 0 1 3 K₄ ∧
      (∀ x, σ.discs m (J 1 2) θ x = 0) ∧ (∀ x, σ.discs m (J 2 3) θ' x = 0) ∧
      (∀ x, σ.discs m (J 1 3) θ'' x = 0) ∧ IsUnit (σ.triangles m K₃ θ θ' θ'') ∧
      (∀ v ≠ θ'', σ.triangles m K₃ θ θ' v = 0) ∧
      HasUnitDiagonal fun (x : Q.Generator 0 1) (v : Q.Generator 0 3) =>
        σ.triangles m K₄ x θ'' v := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let C : Fin 2 → ∀ i j : Fin 4, i < j → Q.PathOn → Prop :=
    ![fun i j h J => Δ.IsRegularPath 3 i j h.ne J,
      fun i j _ J => (∀ (_ : i = 1) (_ : j = 2), ∀ x, σ.discs m J θ x = 0) ∧
        (∀ (_ : i = 2) (_ : j = 3), ∀ x, σ.discs m J θ' x = 0) ∧
        ∀ (_ : i = 1) (_ : j = 3), ∀ x, σ.discs m J θ'' x = 0]
  have hC : ∀ a i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (C a i j h) := by
    intro a i j h
    fin_cases a
    · exact Δ.holdsForGenericPath_isRegularPath hp hp' h.ne
    · show (Δ.pairData i j h.ne).HoldsForGenericPath fun J => _ ∧ _ ∧ _
      by_cases e₁ : i = 1 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := e₁
        obtain ⟨G, hG, hd, hP⟩ := M.cycle₁₂
        exact ⟨G, hG, hd, fun J hJ => ⟨fun _ _ => hP J hJ, fun e => absurd e (by decide),
          fun _ e => absurd e (by decide)⟩⟩
      by_cases e₂ : i = 2 ∧ j = 3
      · obtain ⟨rfl, rfl⟩ := e₂
        obtain ⟨G, hG, hd, hP⟩ := M.cycle₂₃
        exact ⟨G, hG, hd, fun J hJ => ⟨fun e => absurd e (by decide), fun _ _ => hP J hJ,
          fun e => absurd e (by decide)⟩⟩
      by_cases e₃ : i = 1 ∧ j = 3
      · obtain ⟨rfl, rfl⟩ := e₃
        obtain ⟨G, hG, hd, hP⟩ := M.cycle₁₃
        exact ⟨G, hG, hd, fun J hJ => ⟨fun _ e => absurd e (by decide),
          fun e => absurd e (by decide), fun _ _ => hP J hJ⟩⟩
      exact HS.holdsForGenericPath_of_forall _ fun J => ⟨fun a b => absurd ⟨a, b⟩ e₁,
        fun a b => absurd ⟨a, b⟩ e₂, fun a b => absurd ⟨a, b⟩ e₃⟩
  obtain ⟨J, hJ⟩ := HS.exists_paths Δ M.nhds C hC
  have hreg : ∀ i j (h : i < j), Δ.IsRegularPath 3 i j h.ne (J i j) := fun i j h =>
    (hJ i j h).2.2 0
  have h01 := hreg 0 1 (by decide)
  have h12 := hreg 1 2 (by decide)
  have h02 := hreg 0 2 (by decide)
  have h23 := hreg 2 3 (by decide)
  have h13 := hreg 1 3 (by decide)
  have h03 := hreg 0 3 (by decide)
  obtain ⟨K₁, hK₁⟩ := IsBlock.exists_isFamilyOver Δ (by decide) (by decide) (by decide) h01 h12 h02
  obtain ⟨K₂, hK₂⟩ := IsBlock.exists_isFamilyOver Δ (by decide) (by decide) (by decide) h02 h23 h03
  obtain ⟨K₃, hK₃, hu, hz⟩ := M.product _ (hJ 1 2 (by decide)).1 _ (hJ 2 3 (by decide)).1 _
    (hJ 1 3 (by decide)).1 h12.path h23.path h13.path _
    (holdsForGenericTriangleFamily_isFamilyOver Δ (by decide) (by decide) (by decide) h12.path
      h23.path h13.path)
  obtain ⟨K₄, hK₄, hs⟩ := M.small _ (hJ 0 1 (by decide)).1 _ (hJ 1 3 (by decide)).1 _
    (hJ 0 3 (by decide)).1 h01.path h13.path h03.path _
    (holdsForGenericTriangleFamily_isFamilyOver Δ (by decide) (by decide) (by decide) h01.path
      h13.path h03.path)
  exact ⟨J, K₁, K₂, K₃, K₄, hreg, hK₁, hK₂, hK₃, hK₄, ((hJ 1 2 (by decide)).2.2 1).1 rfl rfl,
    ((hJ 2 3 (by decide)).2.2 1).2.1 rfl rfl, ((hJ 1 3 (by decide)).2.2 1).2.2 rfl rfl, hu, hz, hs⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A point without discs is a cycle. -/
theorem SignRule.differential_single_eq_zero {N : ℕ} {D : MultiDiagram N} {m : Fin D.k}
    {σ : SignRule D.Surface D.d} {i j : Fin N} (hij : i ≠ j) {P : D.PathOn}
    {S : Set (D.Generator i j)} {x : S} (h : ∀ y, σ.discs m P x.1 y = 0) (r : ℤ) :
    σ.differential m P S (Finsupp.single x r) = 0 := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  refine Finsupp.ext fun y => ?_
  rw [differential, matrixMap_single_apply, h, mul_zero, Finsupp.zero_apply]

section Block

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {σ : SignRule D.Surface D.d} {i j l o : Fin N}
  {δ : PointedDegree} (hB : IsBlock D) {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  {K : D.FamilyOn} {y : torsionGenerators D m j l}

include hB

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- **The product with a point** whose triangles have a triangular matrix is bijective. -/
theorem bijective_product_right (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hs : HasUnitDiagonal fun (x : D.Generator i j) (v : D.Generator i l) =>
      σ.triangles m K x y.1 v) :
    Function.Bijective ((σ.product m K (torsionGenerators D m i j) _
      (torsionGenerators D m i l)).flip (.single y 1)) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have hT : FurtherTheory.FloerNaturality.IsBlock D univ := fun a _ b _ =>
    windingSpan_eq_of_systemsJoined (hB.joined a b)
  rw [SignRule.product, productMap_flip_single]
  refine (hs.restrict (S := torsionGenerators D m i j) (S' := torsionGenerators D m i l)
    fun x v hne => ?_).bijective
  obtain ⟨ψ⟩ := SignRule.nonempty_triClass_of_triangles_ne_zero hne
  exact mem_torsionGenerators_iff hB.k_eq m hij hjl hil hT (mem_univ _) (mem_univ _) y.2 ψ

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The product with such a point keeps the degree of no other chains. -/
theorem mem_degreeChains_of_product_right (hp : HasProductDegree δ) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (hs : HasUnitDiagonal fun (x : D.Generator i j) (v : D.Generator i l) =>
      σ.triangles m K x y.1 v) (hy : δ (D.pair j l hjl) y.1 = (D.d : ℚ) / 2) {e : ℚ}
    {s : torsionGenerators D m i j →₀ ℤ} (h : (σ.product m K (torsionGenerators D m i j) _
      (torsionGenerators D m i l)).flip (.single y 1) s ∈ degreeChains δ m hil e) :
    s ∈ degreeChains δ m hij e := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have hb := (bijective_product_right hB hij hjl hil hs).1
  rw [SignRule.product, productMap_flip_single] at hb h
  refine mem_supported_of_matrixMap hb (fun x v hne => ?_) h
  have := (SignRule.degree_of_triangles_ne_zero (hij := hij) (hjl := hjl) (hil := hil) hB hp x.2 y.2
    hne).2
  rw [hy, sub_self, add_zero] at this
  rw [mem_ofPred_eq, mem_ofPred_eq, this]

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The product with such a point keeps the degree. -/
theorem mem_degreeChains_product_iff (hp : HasProductDegree δ) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (hs : HasUnitDiagonal fun (x : D.Generator i j) (v : D.Generator i l) =>
      σ.triangles m K x y.1 v) (hy : δ (D.pair j l hjl) y.1 = (D.d : ℚ) / 2) (e : ℚ)
    (s : torsionGenerators D m i j →₀ ℤ) : (σ.product m K (torsionGenerators D m i j) _
      (torsionGenerators D m i l)).flip (.single y 1) s ∈ degreeChains δ m hil e ↔
        s ∈ degreeChains δ m hij e := by
  refine ⟨mem_degreeChains_of_product_right hB hp hij hjl hil hs hy, fun h => ?_⟩
  have := SignRule.product_mem_degreeChains (σ := σ) (K := K) (hil := hil) hB hp h
    (Finsupp.single_mem_supported ℤ (1 : ℤ) hy)
  rwa [sub_self, add_zero] at this

variable {hlo : l ≠ o} {hjo : j ≠ o} {hio : i ≠ o} {Δ : MultiAnalyticData D}
  {J : Fin N → Fin N → D.PathOn} {K₁ K₂ K₃ K₄ : D.FamilyOn} {z : torsionGenerators D m l o}
  {v : torsionGenerators D m j o} (hσ : σ.IsLawful m) (hp : HasProductDegree δ)
  (h₁ : Δ.IsRegularPath 3 i j hij (J i j)) (h₂ : Δ.IsRegularPath 3 j l hjl (J j l))
  (h₃ : Δ.IsRegularPath 3 l o hlo (J l o)) (h₄ : Δ.IsRegularPath 3 i l hil (J i l))
  (h₅ : Δ.IsRegularPath 3 j o hjo (J j o)) (h₆ : Δ.IsRegularPath 3 i o hio (J i o))
  (hK₁ : Δ.IsRegularFamily 3 J i j l K₁) (hK₂ : Δ.IsRegularFamily 3 J i l o K₂)
  (hK₃ : Δ.IsRegularFamily 3 J j l o K₃) (hK₄ : Δ.IsRegularFamily 3 J i j o K₄)
  (cy : ∀ x, σ.discs m (J j l) y.1 x = 0) (cz : ∀ x, σ.discs m (J l o) z.1 x = 0)
  (cv : ∀ x, σ.discs m (J j o) v.1 x = 0) (hu : IsUnit (σ.triangles m K₃ y.1 z.1 v.1))
  (h0 : ∀ w ≠ v.1, σ.triangles m K₃ y.1 z.1 w = 0)
  (hs : HasUnitDiagonal fun (x : D.Generator i j) (w : D.Generator i o) =>
    σ.triangles m K₄ x v.1 w)
  (ey : δ (D.pair j l hjl) y.1 = (D.d : ℚ) / 2) (ez : δ (D.pair l o hlo) z.1 = (D.d : ℚ) / 2)

include hσ h₁ h₂ h₃ h₄ h₅ h₆ hK₁ hK₂ hK₃ hK₄ cy cz hu h0

/-- Products with two corners whose product is the third one. -/
theorem SignRule.IsLawful.exists_unit_of_corners : ∃ u : ℤˣ,
    ∀ s, σ.differential m (J i j) (torsionGenerators D m i j) s = 0 →
      (σ.product m K₂ (torsionGenerators D m i l) _ (torsionGenerators D m i o)).flip (.single z 1)
          ((σ.product m K₁ _ _ _).flip (.single y 1) s) -
        u • (σ.product m K₄ _ _ _).flip (.single v 1) s ∈
          LinearMap.range (σ.differential m (J i o) _) := by
  obtain ⟨μ, hμ⟩ := hσ.exists_assoc hB h₁ h₂ h₃ h₄ h₅ h₆ hK₁ hK₂ hK₃ hK₄
  obtain ⟨u, hu⟩ := hu
  refine ⟨-(μ * u * (-1) ^ (D.d * σ.parity _ _ z.1).val), fun s ds => ?_⟩
  have key := hμ s _ _ ds (differential_single_eq_zero hjl cy 1)
    (differential_single_eq_zero hlo cz 1)
  have : Finite (D.Generator j o) := (D.pair j o hjo).finite_generator
  have hv : σ.product m K₃ (torsionGenerators D m j l) (torsionGenerators D m l o)
      (torsionGenerators D m j o) (.single y 1) ((σ.involution _ ^ D.d) (.single z 1)) =
        ((-1) ^ (D.d * σ.parity _ _ z.1).val * (u : ℤ)) • .single v 1 := by
    classical
    refine Finsupp.ext fun w => ?_
    rw [involution_pow_single, product, productMap_single, one_smul, matrixMap_single_apply,
      Finsupp.smul_apply, Finsupp.single_apply, one_mul]
    split_ifs with h
    · rw [← h, hu, smul_eq_mul, mul_one]
    · rw [h0 _ fun h' => h (Subtype.ext h').symm, mul_zero, smul_zero]
  rw [hv, map_smul] at key
  convert key using 1
  rw [LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.flip_apply, sub_eq_add_neg,
    Units.smul_def, Units.smul_def, Units.val_neg, neg_smul, neg_neg, smul_smul]
  push_cast
  ring_nf

include hp ey ez cv hs

/-- **The products of the first triple are perfect** when the second pair of the quadruple has a
free top. -/
theorem SignRule.IsLawful.isPerfect_of_corners
    (h' : ∃ t, IsFreeTop (σ.differential m (J i l) _) (degreeChains δ m hil (D.d / 2)) t) :
    IsPerfect (σ.differential m (J i j) _) (degreeChains δ m hij (D.d / 2))
      (σ.differential m (J j l) _) (degreeChains δ m hjl (D.d / 2))
      (σ.differential m (J i l) _) (degreeChains δ m hil (D.d / 2))
      (σ.product m K₁ _ _ (torsionGenerators D m i l)) := by
  have ev := (degree_of_triangles_ne_zero (hij := hjl) (hjl := hlo) (hil := hjo) hB hp y.2 z.2
    hu.ne_zero).2
  rw [ey, ez, sub_self, add_zero] at ev
  obtain ⟨u, h⟩ := hσ.exists_unit_of_corners hB h₁ h₂ h₃ h₄ h₅ h₆ hK₁ hK₂ hK₃ hK₄ cy cz hu h0
  exact (hσ.isMarkedProduct hB hp h₁ h₂ h₄ hK₁).isPerfect_of_bijective
    (Finsupp.single_mem_supported _ _ ey) (differential_single_eq_zero hjl cy 1)
    (hσ.isMarkedMap_right hB hp h₄ h₃ h₆ hK₂ (Finsupp.single_mem_supported _ _ ez)
      (differential_single_eq_zero hlo cz 1) _)
    (bijective_product_right hB hij hjo hio hs)
    (fun s => hσ.differential_product_right hB.k_eq hB.isAdmissible h₁ h₅ h₆ hK₄
      (isClassClosed_torsionGenerators m hij) (isClassClosed_torsionGenerators m hjo)
      (isClassClosed_torsionGenerators m hio) s (differential_single_eq_zero hjo cv 1))
    (mem_degreeChains_product_iff hB hp hij hjo hio hs ev _) u h h'

end Block

end RefinedNotions.SignedNaturality
