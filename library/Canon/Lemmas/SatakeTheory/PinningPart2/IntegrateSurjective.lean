import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateStep

/-!
# Integration onto a closed subset with a filtration by cells with sections

Let `f_*` be left adjoint to `f^!`, let `G` be the part of `Q'` supported on a closed `X₀`, `F`
that of `f^! Q'` supported on a closed `Y₀` over it, and `t : f_* F ⟶ G` the trace. If `X₀` has a
filtration by closed subsets whose successive differences are smooth with sections in `Y₀`, and
the boundaries of the sections receive nothing in degree one, every map `Q ⟶ G` comes through
`t`. Consequently, if every map `Q ⟶ f_* F` comes from a class `x : Q ⟶ f_* M` by a map `M ⟶ F`,
every map `Q ⟶ G` comes from `x` by a map `f_* M ⟶ G`.

## Main results

* `SatakeTheory.exists_pull_map_eq_of_section`: one cell.
* `SatakeTheory.pull_map_eq_zero_of_subsingleton`: a piece without classes.
* `SatakeTheory.surjective_comp_trace`: integration is surjective.
* `SatakeTheory.surjective_comp_of_surjective_map`: generation by a class passes along `f`.
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : Operations H) {X Y : SmoothVariety k}

/-- A morphism killed on an open factors through an object supported away from it. -/
theorem exists_comp_eq_of_pull_map_eq_zero (U : Y.obj.left.Opens) {Q G : H Y} (d : Q ⟶ G)
    (hd : (O.pull (openInclusion Y U)).map d = 0) :
    ∃ (G' : H Y) (θ : G' ⟶ G) (d' : Q ⟶ G'), O.vanishesOn Y U G' ∧
      (∀ K, O.vanishesOn Y U K → Function.Bijective fun a : K ⟶ G' => a ≫ θ) ∧ d' ≫ θ = d := by
  obtain ⟨G', θ, hG', hθ, h, hT⟩ := exists_supportedPart O U G
  have h₀ : d ≫ (O.openAdj (openInclusion Y U)).unit.app G = 0 := by
    refine ((O.openAdj (openInclusion Y U)).unit.naturality d).trans ?_
    rw [Functor.comp_map, hd, Functor.map_zero, comp_zero]
  obtain ⟨d', hd'⟩ := Triangle.coyoneda_exact₂ _ hT d h₀
  exact ⟨G', θ, d', hG', hθ, hd'.symm⟩

variable (f : X ⟶ Y) (UX : Y.obj.left.Opens) (V : X.obj.left.Opens) {Q Q' G : H Y} {F : H X}
  {ε : G ⟶ Q'} {δ : F ⟶ (O.pull f).obj Q'}

/-- **One cell.** A map to the part on `X₀` that dies off a closed subset agrees, on an open in
which the next piece has a section, with one through the trace. -/
theorem exists_pull_map_eq_of_section [IsAlgClosed k] (e : O.bang f ≅ O.push f)
    (hε : ∀ K, O.vanishesOn Y UX K → Function.Bijective fun a : K ⟶ G => a ≫ ε)
    (hδ : ∀ K, O.vanishesOn X V K → Function.Bijective fun a : K ⟶ F => a ≫ δ)
    {t : (O.push f).obj F ⟶ G}
    (ht : t ≫ ε = (((O.bangAdj f).ofNatIsoLeft e).homEquiv F Q').symm δ)
    (U Ω : Y.obj.left.Opens) (hU : UX ≤ U) (V' : X.obj.left.Opens) (hV' : V ≤ V')
    (hle : toSchemeHom f ⁻¹ᵁ U ≤ V') {C : SmoothVariety k}
    (s : C ⟶ restrictOpen X (toSchemeHom f ⁻¹ᵁ Ω)) [IsClosedImmersion (toSchemeHom s)]
    (i : C ⟶ restrictOpen Y Ω) [IsClosedImmersion (toSchemeHom i)]
    (hsi : s ≫ restrictHom f Ω _ le_rfl = i)
    (hs : ∀ p, p ∈ toSchemeHom (openInclusion X (toSchemeHom f ⁻¹ᵁ Ω)) ⁻¹ᵁ V' ↔
      p ∉ Set.range (toSchemeHom s))
    (hi : ∀ p, p ∈ toSchemeHom (openInclusion Y Ω) ⁻¹ᵁ U ↔ p ∉ Set.range (toSchemeHom i))
    (hT : ∀ (T : H X) (θ : T ⟶ (O.pull f).obj Q'), O.vanishesOn X V' T →
      O.vanishesOn X (toSchemeHom f ⁻¹ᵁ Ω) T →
      (∀ K, O.vanishesOn X V' K → O.vanishesOn X (toSchemeHom f ⁻¹ᵁ Ω) K →
        Function.Bijective fun a : K ⟶ T => a ≫ θ) →
      Subsingleton (Q ⟶ ((O.push f).obj T)⟦(1 : ℤ)⟧))
    (d : Q ⟶ G) (hd : (O.pull (openInclusion Y U)).map d = 0) :
    ∃ φ : Q ⟶ (O.push f).obj F,
      (O.pull (openInclusion Y Ω)).map (φ ≫ t) = (O.pull (openInclusion Y Ω)).map d := by
  let adj := (O.bangAdj f).ofNatIsoLeft e
  obtain ⟨G', θ, d', hG', hθ, hd'⟩ := exists_comp_eq_of_pull_map_eq_zero O U d hd
  have hε' : ∀ K, O.vanishesOn Y U K → Function.Bijective fun a : K ⟶ G' => a ≫ θ ≫ ε :=
    fun K hK => by
      simpa [Function.comp_def] using (hε K (O.vanishesOn_mono hU hK)).comp (hθ K hK)
  obtain ⟨F', δ', hF', hδ', -⟩ := exists_supportedPart O V' ((O.pull f).obj Q')
  obtain ⟨t', ht'⟩ := (hε' _ (O.vanishesOn_push f (O.vanishesOn_mono hle hF'))).2
    ((adj.homEquiv F' Q').symm δ')
  obtain ⟨φ, hφ⟩ := exists_comp_trace_pull_eq O f U Ω V' e s i hsi hs hi hle hG' hε' hF' hδ'
    ht' hT d'
  obtain ⟨κ, hκ⟩ := (hδ F' (O.vanishesOn_mono hV' hF')).2 δ'
  have hκt : (O.push f).map κ ≫ t = t' ≫ θ := by
    refine (hε _ (O.vanishesOn_mono hU
      (O.vanishesOn_push f (O.vanishesOn_mono hle hF')))).1 ?_
    dsimp only at ht' hκ ⊢
    rw [Category.assoc, Category.assoc, ht, ht', ← adj.homEquiv_naturality_left_symm, hκ]
  refine ⟨φ ≫ (O.push f).map κ, ?_⟩
  rw [Category.assoc, hκt, ← Category.assoc, Functor.map_comp, hφ, ← Functor.map_comp, hd']

/-- A piece of which the restriction receives no map from that of `Q` needs no lift. -/
theorem pull_map_eq_zero_of_subsingleton (U Ω : Y.obj.left.Opens)
    (h : ∀ G', O.vanishesOn Y U G' → (∀ θ : G' ⟶ G, (∀ K, O.vanishesOn Y U K →
        Function.Bijective fun a : K ⟶ G' => a ≫ θ) →
      Subsingleton ((O.pull (openInclusion Y Ω)).obj Q ⟶ (O.pull (openInclusion Y Ω)).obj G')))
    (d : Q ⟶ G) (hd : (O.pull (openInclusion Y U)).map d = 0) :
    (O.pull (openInclusion Y Ω)).map d = 0 := by
  obtain ⟨G', θ, d', hG', hθ, rfl⟩ := exists_comp_eq_of_pull_map_eq_zero O U d hd
  have := h G' hG' θ hθ
  rw [Functor.map_comp, Subsingleton.elim ((O.pull (openInclusion Y Ω)).map d') 0, zero_comp]

/-- **Integration is surjective** onto the part on a closed subset filtered by pieces over each
of which the maps from `Q` come through the trace. -/
theorem surjective_comp_trace (hG : O.vanishesOn Y UX G) {t : (O.push f).obj F ⟶ G}
    (U : ℕ → Y.obj.left.Opens) (N : ℕ) (h₀ : U 0 = ⊤) (hN : U N = UX)
    (hstep : ∀ n < N, ∀ d : Q ⟶ G, (O.pull (openInclusion Y (U (n + 1)))).map d = 0 →
      ∃ φ : Q ⟶ (O.push f).obj F, (O.pull (openInclusion Y (U n))).map (φ ≫ t) =
        (O.pull (openInclusion Y (U n))).map d) :
    Function.Surjective fun φ : Q ⟶ (O.push f).obj F => φ ≫ t := by
  suffices key : ∀ n ≤ N, ∀ d : Q ⟶ G, (O.pull (openInclusion Y (U n))).map d = 0 →
      ∃ φ : Q ⟶ (O.push f).obj F, φ ≫ t = d by
    exact fun d => key N le_rfl d ((hN ▸ hG).eq_of_tgt _ _)
  intro n
  induction n with
  | zero =>
    intro _ d hd
    obtain ⟨G', θ, d', hG', -, rfl⟩ := exists_comp_eq_of_pull_map_eq_zero O (U 0) d hd
    have h := O.isZero_of_cover (fun _ : Unit => U 0) (fun p => ⟨(), h₀.ge trivial⟩) fun _ => hG'
    exact ⟨0, by rw [h.eq_of_tgt d' 0, zero_comp, zero_comp]⟩
  | succ n ih =>
    intro hn d hd
    obtain ⟨φ, hφ⟩ := hstep n (Nat.lt_of_succ_le hn) d hd
    obtain ⟨ψ, hψ⟩ := ih (Nat.le_of_succ_le hn) (d - φ ≫ t)
      (by rw [Functor.map_sub, hφ, sub_self])
    exact ⟨φ + ψ, by rw [Preadditive.add_comp, hψ, add_sub_cancel]⟩

omit [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)] in
/-- **Generation by one class passes along `f`**: if the maps `Q ⟶ f_* F` come from a class `x`
and integration is surjective, the maps `Q ⟶ G` come from `x`. -/
theorem surjective_comp_of_surjective_map {A B : Type*} [Category A] [Category B] (Φ : A ⥤ B)
    {M P : A} {S R : B} (t : Φ.obj P ⟶ R) (x : S ⟶ Φ.obj M)
    (hx : Function.Surjective fun β : M ⟶ P => x ≫ Φ.map β)
    (ht : Function.Surjective fun φ : S ⟶ Φ.obj P => φ ≫ t) :
    Function.Surjective fun b : Φ.obj M ⟶ R => x ≫ b := fun d => by
  obtain ⟨φ, rfl⟩ := ht d
  obtain ⟨β, rfl⟩ := hx φ
  exact ⟨Φ.map β ≫ t, (Category.assoc _ _ _).symm⟩

end SatakeTheory

end
