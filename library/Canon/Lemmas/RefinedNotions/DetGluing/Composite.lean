/-
The determinant lines of composite surfaces and the Mayer–Vietoris sequence.
-/
import Canon.Lemmas.RefinedNotions.DetGluing.Relative
import Canon.Lemmas.RefinedNotions.DetGluing.Surfaces
import Canon.Lemmas.RefinedNotions.DetGluing.Values
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.PowerProducts

/-!
# Composite surfaces and the Mayer–Vietoris sequence

The isomorphism of determinant lines `det Σ₂ ⊗ det Σ₁ → det (Σ₂ ∘ Σ₁)` that comes from the exact
sequence of a triple is the one that the Mayer–Vietoris sequence gives, after a rescaling of lines.

## Main statements

* `RefinedNotions.DetGluing.apply_eq_of_isProduct`: the coordinates of glued elements of lines.
* `RefinedNotions.DetGluing.isMayerVietoris_of_lineEquiv`: the isomorphism for composite surfaces.
-/

open AlgebraicTopology hiding restrictPair
open DetCohomology Function Module Set StatementNotions.OpenModuli
open scoped TensorProduct

universe u v

noncomputable section

namespace RefinedNotions.DetGluing

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z] {A : Set S}
  {f : C(S, Z)} {g : C(T, Z)} {k : C(A, T)} {m l r e m₀ m₁ n₀ n₁ : ℕ}

/-- Split bases remain so after isomorphisms. -/
theorem IsSplit.det_map {V W V' W' U : Type u} [AddCommGroup V] [AddCommGroup W] [AddCommGroup V']
    [AddCommGroup W'] [AddCommGroup U] {i j n : ℕ} {x : Basis (Fin i) ℤ V} {y : Basis (Fin j) ℤ W}
    {w : Basis (Fin n) ℤ (V × W)} (h : IsSplit x y w) (a : V ≃ₗ[ℤ] V') (b : W ≃ₗ[ℤ] W')
    (c : (V' × W') ≃ₗ[ℤ] U) : ∃ h : i + j = n,
      (((((x.map a).prod (y.map b)).reindex finSumFinEquiv).map c).reindex (finCongr h)).det
        ((w.map (a.prodCongr b)).map c) = 1 := by
  obtain ⟨h, hw⟩ := h
  refine ⟨h, Eq.trans ?_ hw⟩
  rw [← det_map_map _ w ((a.prodCongr b).trans c)]
  congr 1

/-- The product of values of orientations along the Mayer–Vietoris sequence. -/
theorem toPair_mul_toPair (h : IsPairGluing A (∅ : Set T) (∅ : Set Z) f g)
    (h' : IsPairGluing A (∅ : Set A) (∅ : Set S) (.id S : C(S, S))
      ((ContinuousMap.id S).restrict A))
    (hk : ∀ a, g (k a) = f a)
    {o : Orientation (relCoboundary A)} {p : Orientation (relCoboundary (∅ : Set A))}
    {os : Orientation (relCoboundary (∅ : Set S))} {ot : Orientation (relCoboundary (∅ : Set T))}
    {oz : Orientation (relCoboundary (∅ : Set Z))}
    (hz : IsProduct h.extension (relRestrict g h.mapsTo_right) o.toLine ot.toLine oz.toLine)
    (hs : IsProduct h'.extension (relRestrict _ h'.mapsTo_right) o.toLine p.toLine os.toLine)
    (x : MayerVietorisBases f g k m l r e)
    {t₀ : Basis (Fin m₀) ℤ (Cohomology T 0)} {t₁ : Basis (Fin m₁) ℤ (Cohomology T 1)}
    {s₀ : Basis (Fin n₀) ℤ (Cohomology S 0)} {s₁ : Basis (Fin n₁) ℤ (Cohomology S 1)}
    (h₀ : IsSplit t₀ s₀ x.pieces₀) (h₁ : IsSplit t₁ s₁ x.pieces₁)
    (c : Basis (Fin 0) ℤ (Cohomology A 1)) :
    oz.toPair.1 _ _ x.whole₀ x.whole₁ * p.toPair.1 _ _ x.common c =
      (-1) ^ (e * l + (m₀ + m₁) * (r + l) + m₀ * (n₀ + n₁)) *
        (ot.toPair.1 _ _ t₀ t₁ * os.toPair.1 _ _ s₀ s₁) := by
  obtain ⟨ra⟩ := o.nonempty_res
  obtain ⟨e₀, h₀⟩ := h₀.det_map (relH0Equiv ∅) (relH0Equiv ∅) (kerSum _ _)
  obtain ⟨e₁, h₁⟩ := h₁.det_map (relH1Equiv ∅) (relH1Equiv ∅) (cokerSum _ _).symm
  have key := baseValue_mul_baseValue h'.isShortExact h.isShortExact
    (h.extension_left.trans h'.extension_left.symm) (restrict_comp_restrict hk) ra hz hs
    (c' := c.map (relH1Equiv ∅)) x.toSum_whole₀ x.difference_pieces₀ x.exists_common x.exists_whole₁
    (t₀.map (relH0Equiv ∅)) (t₁.map (relH1Equiv ∅)) (s₀.map (relH0Equiv ∅)) (s₁.map (relH1Equiv ∅))
    e₀ e₁ h₀ h₁
  refine Units.ext (Eq.trans ?_ (key.trans ?_)) <;> simp [Orientation.toPair_apply]

theorem neg_one_pow_eq (c c' c'' : ℕ) (h₀ : m₀ + n₀ = m + l) (h₁ : m₁ + n₁ = e) :
    (-1 : ℤˣ) ^ ((c + m) * (r + e) + (e * l + (m₀ + m₁) * (r + l) + m₀ * (n₀ + n₁))) =
      (-1) ^ ((n₀ + (r + l)) * (m₀ + m₁) + r * m + (c * (r + e) + c' * m₁ + c'' * n₁) +
        ((c' + m₀) * m₁ + (c'' + n₀) * n₁)) := by
  subst h₁
  have h : (m₁ + n₁) * (m₀ + n₀) = (m₁ + n₁) * (m + l) := congrArg _ h₀
  refine ((Int.units_inv_eq_self _).symm.trans (inv_eq_of_mul_eq_one_left ?_))
  rw [← pow_add]
  refine Even.neg_one_pow ⟨c * (r + (m₁ + n₁)) + (m₀ + m₁) * (r + l) + c' * m₁ + c'' * n₁ + r * m +
    m₀ * n₀ + (m₁ + n₁) * (m₀ + n₀), ?_⟩
  linarith

theorem units_eq {a a' a'' m n x y z p q : ℤˣ} (h : x * p = m * (y * z))
    (h' : a * m = n * (a' * a'')) : a * x * q = n * (a' * y * q) * (a'' * z * p) :=
  calc
    _ = a * (x * p) * q * p := by
      rw [← mul_assoc a, mul_right_comm _ q p, mul_assoc (a * x), Int.units_mul_self, mul_one]
    _ = a * m * (y * z * q * p) := by
      rw [h]
      ac_rfl
    _ = _ := by
      rw [h']
      ac_rfl

variable {B : Set T} {C : Set Z} {K : Type v} [CommRing K] {d : ℤ}

/-- The coordinates of products of elements of determinant lines at bases adapted to the
Mayer–Vietoris sequence. -/
theorem apply_eq_of_isProduct [Subsingleton (relativeCohomology ℤ A ℤ ∅ 1)]
    [Subsingleton (relativeCohomology ℤ B ℤ ∅ 1)] (P : IsPairGluing A B C f g) (hg : MapsTo g B C)
    (hC : C ⊆ range g) (hA : IsOpen A) (hB : IsOpen B)
    (hZ : IsPairGluing C (∅ : Set B) (∅ : Set Z) (.id Z : C(Z, Z))
      (((ContinuousMap.id Z).restrict C).comp (restrictPair g hg)))
    (rA : Res (relCoboundary (∅ : Set A))) (rB : Res (relCoboundary (∅ : Set B)))
    {o : Orientation (relCoboundary A)} {o' : Orientation (relCoboundary B)}
    {o'' : Orientation (relCoboundary C)}
    (H : IsProduct P.extension (relRestrict g P.mapsTo_right) o.toLine o'.toLine o''.toLine)
    {s : surfaceLine K d A} {t : surfaceLine K d B} {z : surfaceLine K d C} {u v : K}
    (hs : surfaceLine.IsRelative s (u • o.toPair.power K d))
    (ht : surfaceLine.IsRelative t (v • o'.toPair.power K d))
    (hz : surfaceLine.IsRelative z ((v * u) • o''.toPair.power K d))
    (x : MayerVietorisBases f g k m l r e) {p : ℕ}
    (t₀ : Basis (Fin m₀) ℤ (Cohomology T 0)) (t₁ : Basis (Fin m₁) ℤ (Cohomology T 1))
    (s₀ : Basis (Fin n₀) ℤ (Cohomology S 0)) (s₁ : Basis (Fin n₁) ℤ (Cohomology S 1))
    (b : Basis (Fin p) ℤ (Cohomology B 0)) (c : Basis (Fin p) ℤ (Cohomology C 0))
    (hk : ∀ a, g (k a) = f a) (h₀ : IsSplit t₀ s₀ x.pieces₀) (h₁ : IsSplit t₁ s₁ x.pieces₁)
    (hb : ∀ i, pullback 0 (restrictPair g hg) (c i) = b i) :
    z.1 _ _ ((x.whole₀.prod c).reindex finSumFinEquiv) x.whole₁ =
      (d * (((n₀ + (r + l)) * (m₀ + m₁) + r * m : ℕ) +
        (lineSign C + lineSign B + lineSign A))).negOnePow •
          (t.1 _ _ ((t₀.prod b).reindex finSumFinEquiv) t₁ *
            s.1 _ _ ((s₀.prod x.common).reindex finSumFinEquiv) s₁) := by
  have hS := isPairGluing_restrict (q := .id A) hA surjective_relCoboundary .id surjective_id
  have hT := isPairGluing_restrict (q := .id B) hB surjective_relCoboundary .id surjective_id
  have h := isPairGluing_empty P hC surjective_relCoboundary
  let cA : Basis (Fin 0) ℤ (relativeCohomology ℤ A ℤ ∅ 1) := .empty _
  let cB : Basis (Fin 0) ℤ (relativeCohomology ℤ B ℤ ∅ 1) := .empty _
  obtain ⟨pA⟩ := Orientation.nonempty_of_res rA
  obtain ⟨pB⟩ := Orientation.nonempty_of_res rB
  obtain ⟨os, hos⟩ := Orientation.exists_isProduct hS.isShortExact o pA
  obtain ⟨ot, hot⟩ := Orientation.exists_isProduct hT.isShortExact o' pB
  obtain ⟨oz, hoz⟩ := Orientation.exists_isProduct hZ.isShortExact o'' pB
  have e₁ := apply_eq_of_isRelative hS hos hs s₀ s₁ x.common
    (fun i => LinearMap.congr_fun (relativeCohomology.map_id ℤ ℤ ∅ 0 _) _) cA
  have e₂ := apply_eq_of_isRelative hT hot ht t₀ t₁ b
    (fun i => LinearMap.congr_fun (relativeCohomology.map_id ℤ ℤ ∅ 0 _) _) cB
  have e₃ := apply_eq_of_isRelative hZ hoz hz x.whole₀ x.whole₁ c hb cB
  have key := toPair_mul_toPair h hS hk (P.assoc hZ hT h (fun _ => rfl) (fun _ => rfl) H hoz hot)
    hos x h₀ h₁ cA
  rw [e₁, e₂, e₃]
  refine PairOrientation.mul_power_eq (k := (n₀ + (r + l)) * (m₀ + m₁) + r * m +
    (finrank ℤ (relativeCohomology ℤ Z ℤ C 0) * (r + e) +
      finrank ℤ (relativeCohomology ℤ T ℤ B 0) * m₁ +
        finrank ℤ (relativeCohomology ℤ S ℤ A 0) * n₁)) ?_ v u _ ?_
  · have sgn := neg_one_pow_eq (r := r) (finrank ℤ (relativeCohomology ℤ Z ℤ C 0))
      (finrank ℤ (relativeCohomology ℤ T ℤ B 0)) (finrank ℤ (relativeCohomology ℤ S ℤ A 0)) h₀.1
      h₁.1
    rw [pow_add _ ((_ + m) * _), pow_add _ (_ + _ + _), pow_add _ ((_ + m₀) * _)] at sgn
    exact units_eq key sgn
  · rw [lineSign, lineSign, lineSign, finrank_eq_card_basis x.whole₁, finrank_eq_card_basis t₁,
      finrank_eq_card_basis s₁]
    simp

theorem units_smul_apply {V W : Type u} [AddCommGroup V] [AddCommGroup W] {K : Type v} [CommRing K]
    {d : ℤ} (u : ℤˣ) (s : linePower K d V W) {m n : ℕ} (b : Basis (Fin m) ℤ V)
    (c : Basis (Fin n) ℤ W) : (u • s).1 m n b c = u • s.1 m n b c :=
  rfl

section Composites

variable {L K : Type u} [CommRing K] {d : ℤ} {α β γ : OpenBoundary L} {n : ℕ}
  {X : OpenClosedFamily α.1 β.1 n} {Y : OpenClosedFamily β.1 γ.1 n} {Z : OpenClosedFamily α.1 γ.1 n}
  {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}

/-- The coordinates of products in the determinant line of a composite surface, at bases adapted to
the Mayer–Vietoris sequence. -/
theorem lineEquiv_apply (h : OpenClosedFamily.IsComposite X Y Z i j)
    {k : C(X.outgoingPart, ExtendedSimplex n × Y.carrier)} {m l r e m₀ m₁ n₀ n₁ p : ℕ}
    (x : MayerVietorisBases (totalMap h.left.1.1) (totalMap h.right.1.1) k m l r e)
    (t₀ : Basis (Fin m₀) ℤ (Cohomology _ 0)) (t₁ : Basis (Fin m₁) ℤ (Cohomology _ 1))
    (s₀ : Basis (Fin n₀) ℤ (Cohomology _ 0)) (s₁ : Basis (Fin n₁) ℤ (Cohomology _ 1))
    (b : Basis (Fin p) ℤ (Cohomology Y.outgoingPart 0))
    (c : Basis (Fin p) ℤ (Cohomology Z.outgoingPart 0))
    (hg : MapsTo (totalMap h.right.1.1) Y.outgoingPart Z.outgoingPart)
    (hk : ∀ a, totalMap h.right.1.1 (k a) = totalMap h.left.1.1 a) (h₀ : IsSplit t₀ s₀ x.pieces₀)
    (h₁ : IsSplit t₁ s₁ x.pieces₁) (hb : ∀ i, pullback 0 (restrictPair _ hg) (c i) = b i)
    (t : surfaceLine K d Y.outgoingPart) (s : surfaceLine K d X.outgoingPart) :
    (h.lineEquiv K d (t ⊗ₜ s)).1 _ _ ((x.whole₀.prod c).reindex finSumFinEquiv) x.whole₁ =
      (d * (((n₀ + (r + l)) * (m₀ + m₁) + r * m : ℕ) +
        (lineSign Z.outgoingPart + lineSign Y.outgoingPart + lineSign X.outgoingPart))).negOnePow •
          (t.1 _ _ ((t₀.prod b).reindex finSumFinEquiv) t₁ *
            s.1 _ _ ((s₀.prod x.common).reindex finSumFinEquiv) s₁) := by
  have P : IsPairGluing X.outgoingPart Y.outgoingPart Z.outgoingPart (totalMap h.left.1.1)
      (totalMap h.right.1.1) := (OpenClosedFamily.isComposite_toOpen_iff.2 h).isPairGluing
  have := subsingleton_outgoingPart X
  have := subsingleton_outgoingPart Y
  have o := (Orientation.nonempty_of_res X.nonempty_res.some).some
  have o' := (Orientation.nonempty_of_res Y.nonempty_res.some).some
  have H := Orientation.exists_isProduct P.isShortExact o o'
  have hs := exists_eq_smul_power (X := X.toOpen) (X.relativeEquiv s) o.toPair
  have ht := exists_eq_smul_power (X := Y.toOpen) (Y.relativeEquiv t) o'.toPair
  exact apply_eq_of_isProduct P hg (outgoingPart_subset_range h) (isOpen_outgoingPart X)
    (isOpen_outgoingPart Y) (isPairGluing_outgoingPart h hg) (nonempty_res_outgoingPart X).some
    (nonempty_res_outgoingPart Y).some H.choose_spec
    (OpenClosedFamily.isRelative_iff.2 hs.choose_spec)
    (OpenClosedFamily.isRelative_iff.2 ht.choose_spec) (OpenClosedFamily.isRelative_iff.2
      (OpenClosedFamily.relativeEquiv_apply_tmul P (h.existsUnique_isGluing K d).choose_spec.1
        (P.isGlued_toPair_iff.2 H.choose_spec) hs.choose_spec ht.choose_spec)) x t₀ t₁ s₀ s₁ b c hk
    h₀ h₁ hb

/-- The isomorphism of determinant lines of a composite surface is the one that the Mayer–Vietoris
sequence gives, after a rescaling of the lines. -/
theorem isMayerVietoris_of_lineEquiv (h : OpenClosedFamily.IsComposite X Y Z i j)
    {φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart}
    (hφ : ∀ t s, φ (t ⊗ₜ s) = (d * (lineSign Z.outgoingPart + lineSign Y.outgoingPart +
      lineSign X.outgoingPart)).negOnePow • h.lineEquiv K d (t ⊗ₜ s)) :
    IsMayerVietoris (totalMap h.left.1.1) (totalMap h.right.1.1) φ := by
  intro k m l r e x m₀ m₁ n₀ n₁ p t₀ t₁ s₀ s₁ b c hg hk h₀ h₁ hb t s
  have key (a c : ℤ) (y : K) :
      (d * a).negOnePow • (d * (c + a)).negOnePow • y = (d * c).negOnePow • y := by
    rw [mul_add, Int.negOnePow_add, smul_smul, mul_left_comm, Int.units_mul_self, mul_one]
  exact (congrArg (fun z : surfaceLine K d Z.outgoingPart =>
    z.1 _ _ ((x.whole₀.prod c).reindex finSumFinEquiv) x.whole₁) (hφ t s)).trans
      ((units_smul_apply _ _ _ _).trans ((congrArg (_ • ·)
        (lineEquiv_apply h x t₀ t₁ s₀ s₁ b c hg hk h₀ h₁ hb t s)).trans (key _ _ _)))

end Composites

end RefinedNotions.DetGluing
