import Canon.Lemmas.MainEquivalence.Reducible.LineContractions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FixedFactors

/-!
# Products of lines with words

Let labels `L n` have maps `L 1 ⊗ L n ⟶ L (n + 1)` that a monoidal functor `D` makes isomorphisms,
and let `K n` be objects with `K (n + 1) ⊗ D (L 1) ≅ K n`.  Let `χ n` be sheaves on the local
systems with `χ (n + 1) ⊗ l ≅ χ n`, where `l` is the value of `D (L 1)` at `x`.  Then the product of
`χ (m + n)` with the word of `L n ⊗ a` and a fixed factor is the word of `a` with the further factor
`K m`.

## Main definition and results

* `MainEquivalence.labelContraction`: labels take `K (m + n)` to `K m`.
* `MainEquivalence.twist_mulHom_comp_absorb`: products of two further factors.
* `MainEquivalence.exists_twistIsos`: products of lines with words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

section Labels

variable {𝒰 𝒱 : Type*} [Category* 𝒰] [MonoidalCategory 𝒰] [Category* 𝒱] [MonoidalCategory 𝒱]
  (D : 𝒱 ⥤ 𝒰) [D.Monoidal]

/-- Products of two labels that a further factor absorbs. -/
theorem whiskerLeft_comp_absorbFirst_comp {K₀ K₁ K₂ : 𝒰} {L L' L'' : 𝒱} {π : L ⊗ L' ⟶ L''}
    {c : K₂ ⊗ D.obj L ≅ K₁} {c' : K₁ ⊗ D.obj L' ≅ K₀} {c'' : K₂ ⊗ D.obj L'' ≅ K₀}
    (h : K₂ ◁ (μ D L L' ≫ D.map π) ≫ c''.hom = (α_ _ _ _).inv ≫ c.hom ▷ _ ≫ c'.hom) (U : 𝒱) :
    K₂ ◁ D.map ((α_ _ _ _).inv ≫ π ▷ U) ≫ (absorbFirst D c'' U).hom =
      (absorbFirst D c (L' ⊗ U)).hom ≫ (absorbFirst D c' U).hom := by
  have h₁ : D.map ((α_ L L' U).inv ≫ π ▷ U) ≫ δ D L'' U =
      δ D L (L' ⊗ U) ≫ D.obj L ◁ δ D L' U ≫ (α_ _ _ _).inv ≫ (μ D L L' ≫ D.map π) ▷ D.obj U := by
    rw [← cancel_epi (μ D L (L' ⊗ U)), ← cancel_epi (D.obj L ◁ μ D L' U)]
    simp
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    whiskerRightIso_hom]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h₁]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, h, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc]
  simp

variable {L : ℕ → 𝒱} (π : ∀ n, L 1 ⊗ L n ⟶ L (n + 1)) [∀ n, IsIso (D.map (π n))] (i : L 0 ≅ 𝟙_ 𝒱)
  {K : ℕ → 𝒰} (κ : ∀ n, K (n + 1) ⊗ D.obj (L 1) ≅ K n)

/-- **Labels `L n` take `K (m + n)` to `K m`.** -/
def labelContraction : ∀ {n m d : ℕ}, m + n = d → (K d ⊗ D.obj (L n) ≅ K m)
  | 0, _, _, h => whiskerLeftIso _ (D.mapIso i ≪≫ (Functor.Monoidal.εIso D).symm) ≪≫ ρ_ _ ≪≫
      eqToIso (congrArg K h.symm)
  | _ + 1, _, 0, h => absurd h (Nat.succ_ne_zero _)
  | n + 1, _, d + 1, h => whiskerLeftIso _ (asIso (D.map (π n))).symm ≪≫
      whiskerLeftIso _ (Functor.Monoidal.μIso D _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (κ d) _ ≪≫ labelContraction (Nat.succ.inj h)

/-- They do this one by one. -/
theorem whiskerLeft_comp_labelContraction {n m d : ℕ} (h : m + n = d) (h' : m + (n + 1) = d + 1) :
    K (d + 1) ◁ (μ D (L 1) (L n) ≫ D.map (π n)) ≫ (labelContraction D π i κ h').hom =
      (α_ _ _ _).inv ≫ (κ d).hom ▷ _ ≫ (labelContraction D π i κ h).hom := by
  rw [labelContraction]
  simp

end Labels

open LabelWord

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒰 𝒱 : Type*} [Category* 𝒰]
  [MonoidalCategory 𝒰] [Category* 𝒱] [MonoidalCategory 𝒱] (V : 𝒰 ⥤ sheafColours B)
  (D : 𝒱 ⥤ 𝒰) [D.Monoidal]

variable {V D} in
/-- **Products of two further factors** of the label at `x`, in words with a further factor. -/
theorem twist_mulHom_comp_absorb [V.Monoidal] {K₀ K₁ K₂ : 𝒰} {L L' L'' : 𝒱} {π : L ⊗ L' ⟶ L''}
    {c : K₂ ⊗ D.obj L ≅ K₁} {c' : K₁ ⊗ D.obj L' ≅ K₀} {c'' : K₂ ⊗ D.obj L'' ≅ K₀}
    (h : K₂ ◁ (μ D L L' ≫ D.map π) ≫ c''.hom = (α_ _ _ _).inv ≫ c.hom ▷ _ ≫ c'.hom)
    (a : LabelWord x 𝒱) : Hom.twist (V := V) K₂ (mulHom π a) ≫ (a.absorb V D c'').hom =
      (((mul L').obj a).absorb V D c).hom ≫ (a.absorb V D c').hom := by
  refine ((labelWords x V D _).map_comp _ _).symm.trans
    (Eq.trans (congrArg (labelWords x V D _).map ?_) ((labelWords x V D _).map_comp _ _))
  exact Prod.ext (Prod.ext (whiskerLeft_comp_absorbFirst_comp D h a.labels.1) rfl) rfl

variable [V.Monoidal] {L : ℕ → 𝒱} (π : ∀ n, L 1 ⊗ L n ⟶ L (n + 1)) [∀ n, IsIso (D.map (π n))]
  (i : L 0 ≅ 𝟙_ 𝒱) {K : ℕ → 𝒰} (κ : ∀ n, K (n + 1) ⊗ D.obj (L 1) ≅ K n)

include i in
/-- **Products of lines with words** are words with a further factor. -/
theorem exists_twistIsos [D.Full] (hK : ∀ n, (tensorLeft (K n)).Full) (N : 𝒱)
    {χ : ℕ → sheafColours (localSystems X B)}
    (p : ∀ d, χ (d + 1) ⊗ (colourPullback (evaluationAt x B)).obj (V.obj (D.obj (L 1))) ≅ χ d)
    (g₀ : χ 0 ⊗ (colourPullback (evaluationAt x B)).obj (V.obj (D.obj N)) ≅
      (colourPullback (evaluationAt x B)).obj (V.obj (K 0)))
    [(tensorRight ((colourPullback (evaluationAt x B)).obj (V.obj (D.obj (L 1))))).Full]
    [(tensorRight ((colourPullback (evaluationAt x B)).obj (V.obj (D.obj (L 1))))).Faithful] :
    ∃ u : ∀ {m n d : ℕ}, m + n = d → ∀ a : LabelWord x 𝒱,
        (χ d ⊗ (sheavesWith (D ⋙ V) N).obj ((mul (L n)).obj a) ≅ a.twist V D (K m)),
      (∀ {m n d : ℕ} (h : m + n = d) (a : LabelWord x 𝒱),
        χ (d + 1) ◁ ((mulWith (D ⋙ V) N (L 1) ((mul (L n)).obj a)).hom ≫
          (sheavesWith (D ⋙ V) N).map (mulHom (π n) a)) ≫
            (u (n := n + 1) (d := d + 1) (congrArg (· + 1) h) a).hom =
              (α_ _ _ _).inv ≫ (p d).hom ▷ _ ≫ (u h a).hom) ∧
      (∀ {m n d : ℕ} (h : m + n = d) {a b : LabelWord x 𝒱} (i : a ⟶ b),
        χ d ◁ (sheavesWith (D ⋙ V) N).map ((mul (L n)).map i) ≫ (u h b).hom =
          (u h a).hom ≫ Hom.twist (K m) i) ∧
      ∀ {m n d : ℕ} (h : m + (n + 1) = d) (h' : m + 1 + n = d) (a : LabelWord x 𝒱),
        ∃ i : (mul (L n)).obj ((mul (L 1)).obj a) ⟶ (mul (L (n + 1))).obj a,
          χ d ◁ (sheavesWith (D ⋙ V) N).map i ≫ (u h a).hom =
            (u h' ((mul (L 1)).obj a)).hom ≫ (a.absorb V D (κ m)).hom := by
  obtain ⟨g, -, hg⟩ := exists_lineIsos
    (A := fun d => χ d ⊗ (colourPullback (evaluationAt x B)).obj (V.obj (D.obj N)))
    (B := fun d => (colourPullback (evaluationAt x B)).obj (V.obj (K d)))
    (fun d => α_ _ _ _ ≪≫ whiskerLeftIso _ (β_ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (p d) _)
    (fun d => Functor.Monoidal.μIso (V ⋙ colourPullback (evaluationAt x B)) (K (d + 1))
      (D.obj (L 1)) ≪≫ (V ⋙ colourPullback (evaluationAt x B)).mapIso (κ d)) g₀
  refine ⟨fun {m n d} h a => ((mul (L n)).obj a).absorbFactor V D (g d) ≪≫
    a.absorb V D (labelContraction D π i κ h), fun {m n d} h a => ?_, fun {m n d} h {a b} j => ?_,
    fun {m n d} h h' a => ?_⟩
  · have h₁ := map_comp_absorbFactor V D (g (d + 1)) (mulHom (π n) a)
    have h₂ := twist_mulHom_comp_absorb (V := V)
      (whiskerLeft_comp_labelContraction D π i κ h (congrArg (· + 1) h)) a
    have h₃ := mulWith_comp_absorbFactor V D (κ d) (p d) (g := g d) (g' := g (d + 1)) (hg d)
      ((mul (L n)).obj a)
    rw [MonoidalCategory.whiskerLeft_comp]
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% h₁, h₂, reassoc_of% h₃]
  · have h₁ := map_comp_absorbFactor V D (g d) ((mul (L n)).map j)
    have h₂ := twist_comp_absorb (V := V) (labelContraction D π i κ h) j
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% h₁, h₂]
  · have := hK d
    obtain ⟨s, hs⟩ := (tensorLeft (K d)).map_surjective ((α_ _ _ _).inv ≫
      (labelContraction D π i κ h').hom ▷ _ ≫ (κ m).hom ≫ (labelContraction D π i κ h).inv)
    obtain ⟨σ, hσ⟩ := D.map_surjective (δ D _ _ ≫ s)
    have h₁ := map_comp_absorbFactor V D (N := N) (g d) (mulHom σ a)
    have h₂ := twist_mulHom_comp_absorb (V := V) (π := σ) (c := labelContraction D π i κ h')
      (c' := κ m) (c'' := labelContraction D π i κ h) (by
        rw [hσ, Functor.Monoidal.μ_δ_assoc]
        exact (congrArg (· ≫ _) hs).trans (by simp)) a
    refine ⟨mulHom σ a, ?_⟩
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% h₁, h₂]

end MainEquivalence

end
