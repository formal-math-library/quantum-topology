/-
Glued sections of the determinant lines.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Products

/-!
# Glued sections of the determinant lines

The sections of the determinant lines over families of surfaces that consist of two pieces are the
products of sections over the pieces.

## Main results

* `StatementNotions.OpenModuli.TwistedSimplex.existsUnique_glues`: glued sections exist and are
  unique.
* `StatementNotions.OpenModuli.TwistedSimplex.exists_tensorEquiv`: they are the values of an
  isomorphism on the tensor product.
-/

open AlgebraicTopology CategoryTheory ChainFactorization Function Opposite TensorProduct

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section Pairs

open DetCohomology

variable {S T Z S' T' Z' : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z]
  [TopologicalSpace S'] [TopologicalSpace T'] [TopologicalSpace Z'] {A : Set S} {B : Set T}
  {C : Set Z} {A' : Set S'} {B' : Set T'} {C' : Set Z'} {i : C(S, Z)} {j : C(T, Z)} {i' : C(S', Z')}
  {j' : C(T', Z')} {u : C(S', S)} {v : C(T', T)} {w : C(Z', Z)} {hu : Set.MapsTo u A' A}
  {hv : Set.MapsTo v B' B} {hw : Set.MapsTo w C' C}

/-- Maps of glued pairs that are bijective on cohomology carry glued orientations to glued ones. -/
theorem IsPairGluing.isGlued_pull (h : IsPairGluing A B C i j) (h' : IsPairGluing A' B' C' i' j')
    (hu' : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i u hu))
    (hv' : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i v hv))
    (hw' : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i w hw)) (hi : ∀ x, w (i' x) = i (u x))
    (hj : ∀ y, w (j' y) = j (v y)) (a : Res (relCoboundary A)) (b : Res (relCoboundary B))
    (c : Res (relCoboundary C)) {o : PairOrientation A} {o' : PairOrientation B}
    {o'' : PairOrientation C} (H : PairOrientation.IsGlued i j o o' o'') :
    PairOrientation.IsGlued i' j' (o.pull u hu hu') (o'.pull v hv hv') (o''.pull w hw hw') := by
  obtain ⟨o, rfl⟩ := Orientation.exists_toPair_eq a o
  obtain ⟨o', rfl⟩ := Orientation.exists_toPair_eq b o'
  obtain ⟨o'', rfl⟩ := Orientation.exists_toPair_eq c o''
  have ha := isQuis_of_bijective_map hu'
  have hb := isQuis_of_bijective_map hv'
  have hc := isQuis_of_bijective_map hw'
  rw [Orientation.pull_toPair hu' ha, Orientation.pull_toPair hv' hb,
    Orientation.pull_toPair hw' hc, h'.isGlued_toPair_iff, h.isProduct_map_iff h' ha hb hc hi hj]
  exact h.isGlued_toPair_iff.1 H

end Pairs

variable {L K : Type u} [CommRing K] {d e e' e'' : ℤ} {m n : ℕ} {α α' α'' β β' β'' : OpenBoundary L}

/-- The first summand of a disjoint union as the earlier piece. -/
theorem SurfaceFamily.IsUnion.isPieces_left {X : SurfaceFamily α.1 α'.1 n}
    {Y : SurfaceFamily β.1 β'.1 n} {Z : SurfaceFamily (α.union β).1 (α'.union β').1 n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : IsUnion X Y Z i j) : IsPieces i j := by
  refine ⟨_, _, h.isPairGluing.symm ?_, fun _ => rfl, fun _ => rfl⟩
  rintro ⟨b, y⟩ ⟨b', x⟩ hxy
  obtain ⟨rfl, hxy⟩ := Prod.mk.inj hxy
  exact h.ne b x y hxy.symm

namespace TwistedSimplex

theorem line_sectionEquiv {X : OpenClosedFamily α.1 β.1 n} (o : X.toOpen.DetOrientation) (r : K) :
    line ⟨X, OpenClosedFamily.sectionEquiv K d o r⟩ = r • o.power K d :=
  OpenClosedFamily.relativeEquiv_sectionMap o r

theorem eq_of_line_eq {X : OpenClosedFamily α.1 β.1 n}
    {s t : (detSystem K d α.1 β.1).obj (op X.simplex) e} (h : line ⟨X, s⟩ = line ⟨X, t⟩) : s = t :=
  Subtype.ext (X.relativeEquiv.injective h)

section Pieces

variable {x : TwistedSimplex (det K d α β) n e} {y : TwistedSimplex (det K d α' β') n e'}
  {z : TwistedSimplex (det K d α'' β'') n e''} {i : ExtendedSimplex n → x.1.carrier → z.1.carrier}
  {j : ExtendedSimplex n → y.1.carrier → z.1.carrier}

/-- Sections are glued if the orientations of which they are multiples are. -/
theorem glues_of_line_eq {o : x.1.toOpen.DetOrientation} {o' : y.1.toOpen.DetOrientation}
    {o'' : z.1.toOpen.DetOrientation} {r r' : K} (h : SurfaceFamily.IsGlued i j o o' o'')
    (hx : x.line = r • o.power K d) (hy : y.line = r' • o'.power K d)
    (hz : z.line = (r' * r) • o''.power K d) : Glues x y z i j :=
  ⟨o, o', o'', r, r', h, hx, hy, hz⟩

/-- The product of sections that are not zero is not zero. -/
theorem ne_zero_of_glues [NoZeroDivisors K] (hx : x.2 ≠ 0) (hy : y.2 ≠ 0)
    (H : Glues x y z i j) : z.2 ≠ 0 := fun hz => by
  obtain ⟨o, r, hr⟩ := x.exists_line_eq
  obtain ⟨o', r', hr'⟩ := y.exists_line_eq
  obtain ⟨o'', -, h⟩ := exists_line_eq_of_glues H hr hr'
  have h0 : r' * r = 0 := eq_of_smul_power_eq
    (h.symm.trans ((line_eq_zero_iff.2 hz).trans (zero_smul K (o''.power K d)).symm))
  rcases mul_eq_zero.1 h0 with rfl | rfl
  · exact hy (line_eq_zero_iff.1 (hr'.trans (zero_smul K _)))
  · exact hx (line_eq_zero_iff.1 (hr.trans (zero_smul K _)))

end Pieces

variable {X : OpenClosedFamily α.1 β.1 n} {Y : OpenClosedFamily α'.1 β'.1 n}
  {Z : OpenClosedFamily α''.1 β''.1 n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
  {j : ExtendedSimplex n → Y.carrier → Z.carrier}

theorem glues_unique (h : SurfaceFamily.IsPieces (X := X.toOpen) (Y := Y.toOpen) (Z := Z.toOpen)
      i j) {o : X.toOpen.DetOrientation} {o' : Y.toOpen.DetOrientation}
    {p q : Z.toOpen.DetOrientation} (hp : SurfaceFamily.IsGlued i j o o' p)
    (hq : SurfaceFamily.IsGlued i j o o' q) : p = q :=
  (SurfaceFamily.detEquiv _).injective ((h.isGlued_iff.1 hp).unique (h.isGlued_iff.1 hq))

/-- Glued sections exist and are unique. -/
theorem existsUnique_glues
    (h : SurfaceFamily.IsPieces (X := X.toOpen) (Y := Y.toOpen) (Z := Z.toOpen) i j)
    (he : e'' = e' + e) (s : (detSystem K d α.1 β.1).obj (op X.simplex) e)
    (t : (detSystem K d α'.1 β'.1).obj (op Y.simplex) e') :
    ∃! u : (detSystem K d α''.1 β''.1).obj (op Z.simplex) e'',
      Glues ⟨X, s⟩ ⟨Y, t⟩ ⟨Z, u⟩ i j := by
  obtain ⟨u, hu⟩ := exists_glues ⟨X, s⟩ ⟨Y, t⟩ h he
  refine ⟨u, hu, fun v hv => eq_of_line_eq ?_⟩
  obtain ⟨o, r, hr⟩ := exists_line_eq ⟨X, s⟩
  obtain ⟨o', r', hr'⟩ := exists_line_eq ⟨Y, t⟩
  obtain ⟨p, hp, hu'⟩ := exists_line_eq_of_glues hu hr hr'
  obtain ⟨q, hq, hv'⟩ := exists_line_eq_of_glues hv hr hr'
  rw [hu', hv', glues_unique h hp hq]

/-- The determinant line of a surface that consists of two pieces is the tensor product of those of
the pieces. -/
theorem exists_tensorEquiv
    (h : SurfaceFamily.IsPieces (X := X.toOpen) (Y := Y.toOpen) (Z := Z.toOpen) i j) :
    ∃ φ : (detSystem K d α'.1 β'.1).obj (op Y.simplex) (d * Y.degree) ⊗[K]
        (detSystem K d α.1 β.1).obj (op X.simplex) (d * X.degree) ≃ₗ[K]
          (detSystem K d α''.1 β''.1).obj (op Z.simplex) (d * Z.degree),
      ∀ s t u, Glues ⟨X, s⟩ ⟨Y, t⟩ ⟨Z, u⟩ i j ↔ φ (t ⊗ₜ s) = u := by
  obtain ⟨o⟩ := nonempty_detOrientation X.toOpen
  obtain ⟨o'⟩ := nonempty_detOrientation Y.toOpen
  obtain ⟨o'', ho⟩ := h.exists_isGlued o o'
  have hd : Z.degree = Y.degree + X.degree := by
    rw [add_comm, ← X.degree_toOpen, ← Y.degree_toOpen, ← Z.degree_toOpen,
      h.degree_eq (X.toOpen.detEquiv o) (Y.toOpen.detEquiv o')]
  let φ := TensorProduct.congr (OpenClosedFamily.sectionEquiv K d o').symm
    (OpenClosedFamily.sectionEquiv K d o).symm ≪≫ₗ TensorProduct.lid K K ≪≫ₗ
      OpenClosedFamily.sectionEquiv K d o''
  have key : ∀ s t, Glues ⟨X, s⟩ ⟨Y, t⟩ ⟨Z, φ (t ⊗ₜ s)⟩ i j := fun s t => by
    obtain ⟨r, rfl⟩ := (OpenClosedFamily.sectionEquiv K d o).surjective s
    obtain ⟨r', rfl⟩ := (OpenClosedFamily.sectionEquiv K d o').surjective t
    refine glues_of_line_eq ho (line_sectionEquiv o r) (line_sectionEquiv o' r') ?_
    have : φ (OpenClosedFamily.sectionEquiv K d o' r' ⊗ₜ OpenClosedFamily.sectionEquiv K d o r) =
        OpenClosedFamily.sectionEquiv K d o'' (r' * r) := by simp [φ]
    exact (congrArg (fun u => Z.relativeEquiv (Subtype.val u)) this).trans (line_sectionEquiv o'' _)
  refine ⟨φ, fun s t u => ⟨fun hu => ?_, fun hu => hu ▸ key s t⟩⟩
  exact (existsUnique_glues h (by rw [hd, mul_add]) s t).unique (key s t) hu

/-- Maps of surfaces that respect the pieces carry glued sections to glued sections. -/
theorem glues_map {x : TwistedSimplex (det K d α β) m e} {y : TwistedSimplex (det K d α' β') m e'}
    {z : TwistedSimplex (det K d α'' β'') m e''}
    {i' : ExtendedSimplex m → x.1.carrier → z.1.carrier}
    {j' : ExtendedSimplex m → y.1.carrier → z.1.carrier} (h : SurfaceFamily.IsPieces
      (X := X.toOpen) (Y := Y.toOpen) (Z := Z.toOpen) i j)
    (h' : SurfaceFamily.IsPieces (X := x.1.toOpen) (Y := y.1.toOpen) (Z := z.1.toOpen) i' j')
    (f : X.simplex ⟶ x.1.simplex) (g : Y.simplex ⟶ y.1.simplex) (k : Z.simplex ⟶ z.1.simplex)
    (hf : f.1.1 = k.1.1) (hg : g.1.1 = k.1.1)
    (hi : ∀ b p, k.1.2 b (i b p) = i' (ExtendedSimplex.map k.1.1 b) (f.1.2 b p))
    (hj : ∀ b q, k.1.2 b (j b q) = j' (ExtendedSimplex.map k.1.1 b) (g.1.2 b q))
    (H : Glues x y z i' j') :
    Glues ⟨X, (detSystem K d α.1 β.1).map f.op e x.2⟩
      ⟨Y, (detSystem K d α'.1 β'.1).map g.op e' y.2⟩
      ⟨Z, (detSystem K d α''.1 β''.1).map k.op e'' z.2⟩ i j := by
  obtain ⟨o, r, hr⟩ := x.exists_line_eq
  obtain ⟨o', r', hr'⟩ := y.exists_line_eq
  obtain ⟨o'', ho, hz⟩ := exists_line_eq_of_glues H hr hr'
  refine glues_of_line_eq ?_ (line_map f hr) (line_map g hr') (line_map k hz)
  obtain ⟨F, G, hF, hF', hG'⟩ := h
  obtain ⟨F', G', ho₁, ho₂, ho⟩ := ho
  obtain ⟨F'', G'', hF'', h₁, h₂⟩ := h'
  obtain rfl : F'' = F' := ContinuousMap.ext fun q => (h₁ q).trans (ho₁ q).symm
  obtain rfl : G'' = G' := ContinuousMap.ext fun q => (h₂ q).trans (ho₂ q).symm
  obtain ⟨a⟩ := x.1.toOpen.nonempty_res
  obtain ⟨b⟩ := y.1.toOpen.nonempty_res
  obtain ⟨c⟩ := z.1.toOpen.nonempty_res
  refine ⟨F, G, hF', hG', hF''.isGlued_pull hF _ _ _ (fun q => ?_) (fun q => ?_) a b c ho⟩
  · rw [hF', ho₁]
    exact Prod.ext (congrArg (fun θ => ExtendedSimplex.map θ q.1) hf.symm) ((hi q.1 q.2).trans
      (congrArg (fun θ => i' (ExtendedSimplex.map θ q.1) (f.1.2 q.1 q.2)) hf.symm))
  · rw [hG', ho₂]
    exact Prod.ext (congrArg (fun θ => ExtendedSimplex.map θ q.1) hg.symm) ((hj q.1 q.2).trans
      (congrArg (fun θ => j' (ExtendedSimplex.map θ q.1) (g.1.2 q.1 q.2)) hg.symm))

/-- Simplices glued from isomorphic ones are isomorphic, also after pullbacks. -/
theorem IsComposite.isIso_comap {γ : OpenBoundary L} {θ : Fin (m + 1) → Fin (n + 1)}
    {x : TwistedSimplex (det K d α β) m e} {y : TwistedSimplex (det K d β γ) m e'}
    {x' : TwistedSimplex (det K d α β) n e} {y' : TwistedSimplex (det K d β γ) n e'}
    {z : TwistedSimplex (det K d α γ) m (e' + e)} {z' : TwistedSimplex (det K d α γ) n (e' + e)}
    (hz : y.IsComposite x z) (hz' : y'.IsComposite x' z') (hx : x.IsIso (x'.comap θ))
    (hy : y.IsIso (y'.comap θ)) : z.IsIso (z'.comap θ) := by
  obtain ⟨X, s⟩ := x
  obtain ⟨Y, t⟩ := y
  obtain ⟨Z, u⟩ := z
  obtain ⟨i, j, h, H⟩ := hz
  obtain ⟨i', j', h', H'⟩ := hz'
  obtain ⟨f, hf, rfl⟩ : ∃ f : X.simplex ⟶ (x'.comap θ).1.simplex, f.1.1 = id ∧
    (detSystem K d α.1 β.1).map f.op e (x'.comap θ).2 = s := hx
  obtain ⟨g, hg, rfl⟩ : ∃ g : Y.simplex ⟶ (y'.comap θ).1.simplex, g.1.1 = id ∧
    (detSystem K d β.1 γ.1).map g.op e' (y'.comap θ).2 = t := hy
  have h := OpenClosedFamily.isComposite_toOpen_iff.2 h
  have h' := OpenClosedFamily.isComposite_toOpen_iff.2 h'
  obtain ⟨χ, hχ, hi, hj⟩ := h.exists_isIso (h'.comap θ)
    (OpenClosedFamily.isIso_toOpen_iff.2 (ModuliSimplex.isIso_of_eq_id f hf))
    (OpenClosedFamily.isIso_toOpen_iff.2 (ModuliSimplex.isIso_of_eq_id g hg))
  have hχ : Z.IsIso (z'.1.comap θ) χ := OpenClosedFamily.isIso_toOpen_iff.1 hχ
  let k : Z.simplex ⟶ (z'.comap θ).1.simplex :=
    ⟨(id, χ), hχ.trans (OpenClosedFamily.isIso_of_eq (z'.1.comap θ).comap_id.symm)⟩
  have key := glues_map (X := x'.1.comap θ) (Y := y'.1.comap θ) (Z := z'.1.comap θ)
    (h'.comap θ).isPieces h'.isPieces (ModuliSimplex.proj θ x'.1) (ModuliSimplex.proj θ y'.1)
    (ModuliSimplex.proj θ z'.1) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) H'.glues
  exact ⟨k, rfl, (existsUnique_glues h.isPieces rfl _ _).unique
    (glues_map (x := x'.comap θ) (y := y'.comap θ) (z := z'.comap θ) h.isPieces
      (h'.comap θ).isPieces f g k hf hg (fun b p => (hi b p).trans (by rw [simplexMap_id]))
      (fun b q => (hj b q).trans (by rw [simplexMap_id])) key) H.glues⟩

/-- Glued sections do not depend on the order in which three surfaces are glued. -/
theorem glues_assoc {γ δ : OpenBoundary L} {e₁ e₂ e₃ e₄ e₅ e₆ : ℤ}
    {x : TwistedSimplex (det K d α β) n e₁} {y : TwistedSimplex (det K d β γ) n e₂}
    {z : TwistedSimplex (det K d γ δ) n e₃} {v : TwistedSimplex (det K d α γ) n e₄}
    {w : TwistedSimplex (det K d β δ) n e₅} {t : TwistedSimplex (det K d α δ) n e₆} {i j k l p q m}
    (h₁ : OpenClosedFamily.IsComposite x.1 y.1 v.1 i j)
    (h₂ : OpenClosedFamily.IsComposite v.1 z.1 t.1 k l)
    (h₃ : OpenClosedFamily.IsComposite y.1 z.1 w.1 p q)
    (h₄ : OpenClosedFamily.IsComposite x.1 w.1 t.1 (fun b => k b ∘ i b) m)
    (hp : ∀ b y, m b (p b y) = k b (j b y)) (hq : ∀ b z, m b (q b z) = l b z)
    (g₁ : Glues x y v i j) (g₂ : Glues v z t k l) (g₃ : Glues y z w p q) :
    Glues x w t (fun b => k b ∘ i b) m := by
  obtain ⟨a, r, hr⟩ := x.exists_line_eq
  obtain ⟨b, r', hr'⟩ := y.exists_line_eq
  obtain ⟨c, r'', hr''⟩ := z.exists_line_eq
  obtain ⟨v₀, hv, hv'⟩ := exists_line_eq_of_glues g₁ hr hr'
  obtain ⟨w₀, hw, hw'⟩ := exists_line_eq_of_glues g₃ hr' hr''
  obtain ⟨t₀, ht, ht'⟩ := exists_line_eq_of_glues g₂ hv' hr''
  refine glues_of_line_eq ((SurfaceFamily.detOrientationTheory L).assoc
    (OpenClosedFamily.isComposite_toOpen_iff.2 h₁) (OpenClosedFamily.isComposite_toOpen_iff.2 h₂)
    (OpenClosedFamily.isComposite_toOpen_iff.2 h₃) (OpenClosedFamily.isComposite_toOpen_iff.2 h₄)
    hp hq hv ht hw) hr hw' ?_
  rw [ht', mul_assoc]

theorem smul_smul_eq_of_eq_zero_or {M : Type*} [AddCommGroup M] [Module K M] {r : K} {a b : ℤ}
    {v : M} (h : r = 0 ∨ a = b) :
    (a.negOnePow : ℤ) • r • v = r • (b.negOnePow : ℤ) • v := by
  rcases h with rfl | rfl
  · rw [zero_smul, zero_smul, smul_zero]
  · exact smul_comm _ _ _

/-- The sign by which the exchange of two pieces changes the power of an orientation. -/
theorem power_ite (o : X.toOpen.DetOrientation) (a b : ℤ) :
    PairOrientation.power K d (if Even (a * b) then o else -o) =
      (((d * a) * (d * b)).negOnePow : ℤ) • PairOrientation.power K d o := by
  split_ifs with h
  · rw [Int.negOnePow_even _ (by
      rw [show d * a * (d * b) = d * d * (a * b) by ring]
      exact h.mul_left _), Units.val_one, one_smul]
  · have : (d * a * (d * b)).negOnePow = d.negOnePow := by
      rw [Int.negOnePow_eq_iff, show d * a * (d * b) - d = d * (d * (a * b) - 1) by ring]
      rcases Int.even_or_odd d with hd | hd
      · exact hd.mul_right _
      · exact ((hd.mul (Int.not_even_iff_odd.1 h)).sub_odd odd_one).mul_left _
    rw [PairOrientation.power_neg, this, Int.cast_smul_eq_zsmul]

/-- The exchange of the pieces of a disjoint union changes glued sections by a sign. -/
theorem glues_swap {x : TwistedSimplex (det K d α β) n e} {y : TwistedSimplex (det K d α' β') n e'}
    {i : ExtendedSimplex n → x.1.carrier → Z.carrier}
    {j : ExtendedSimplex n → y.1.carrier → Z.carrier}
    (h : SurfaceFamily.IsPieces (X := x.1.toOpen) (Y := y.1.toOpen) (Z := Z.toOpen) i j)
    (h' : SurfaceFamily.IsPieces (X := y.1.toOpen) (Y := x.1.toOpen) (Z := Z.toOpen) j i)
    {u : (detSystem K d α''.1 β''.1).obj (op Z.simplex) e''} (H : Glues x y ⟨Z, u⟩ i j) :
    Glues y x ⟨Z, ((e * e').negOnePow : ℤ) • u⟩ j i := by
  obtain ⟨o, r, hr⟩ := x.exists_line_eq
  obtain ⟨o', r', hr'⟩ := y.exists_line_eq
  obtain ⟨o'', ho, hu⟩ := exists_line_eq_of_glues H hr hr'
  refine glues_of_line_eq
    (o'' := if Even (x.1.toOpen.degree * y.1.toOpen.degree) then o'' else -o'')
    (h'.isGlued_iff.2 ?_) hr' hr ?_
  · rw [apply_ite (SurfaceFamily.detEquiv _), SurfaceFamily.detEquiv_neg]
    exact (h.isGlued_iff.1 ho).swap h'
  · have key : line ⟨Z, ((e * e').negOnePow : ℤ) • u⟩ = ((e * e').negOnePow : ℤ) • line ⟨Z, u⟩ :=
      map_zsmul (Z.relativeEquiv (K := K) (d := d)) _ _
    have h0 : r' * r = 0 ∨ e * e' = d * x.1.toOpen.degree * (d * y.1.toOpen.degree) := by
      by_cases hx : e = d * x.1.degree
      · by_cases hy : e' = d * y.1.degree
        · exact .inr (congrArg₂ (· * ·) (hx.trans (congrArg (d * ·) x.1.degree_toOpen.symm))
            (hy.trans (congrArg (d * ·) y.1.degree_toOpen.symm)))
        · exact .inl (by rw [eq_zero_of_ne hr' hy, zero_mul])
      · exact .inl (by rw [eq_zero_of_ne hr hx, mul_zero])
    refine key.trans ((congrArg _ hu).trans ?_)
    refine Eq.trans ?_ (congrArg₂ (· • ·) (mul_comm r' r) (power_ite o'' _ _).symm)
    exact smul_smul_eq_of_eq_zero_or h0

/-- The section of the thinnest strips is the power of their orientation. -/
theorem IsStrip.line_eq {s : TwistedSimplex (det K d α β) n 0} {f : BoundaryIso α.1 β.1}
    (h : s.IsStrip f) :
    ∃ h' : SurfaceFamily.IsStrip f s.1.toOpen, s.line = (1 : K) • h'.one.toPair.power K d := by
  have h' : SurfaceFamily.IsStrip f s.1.toOpen := h.1
  obtain ⟨b, c, ho⟩ := Orientation.isOne_toPair.2 h'.isOne_one
  refine ⟨h', linePower.ext_apply b c (((isStrip_iff b c).1 h).2.trans (Eq.symm ?_))⟩
  exact (one_mul _).trans ((congrArg (fun u : ℤˣ => (u ^ d) • (1 : K)) ho).trans
    (by rw [one_zpow, one_smul]))

/-- Gluing thinnest strips to the outgoing boundaries of a surface does not change its section. -/
theorem glues_strip_right {x : TwistedSimplex (det K d α β) n e}
    {s : TwistedSimplex (det K d β β) n 0} (hs : s.IsStrip (.refl β.1)) {j}
    (h : OpenClosedFamily.IsComposite x.1 s.1 x.1 (fun _ p => p) j) :
    Glues x s x (fun _ p => p) j := by
  obtain ⟨o, r, hr⟩ := x.exists_line_eq
  obtain ⟨h', hs⟩ := hs.line_eq
  exact glues_of_line_eq ((SurfaceFamily.detOrientationTheory L).glues_one_right h'
    (OpenClosedFamily.isComposite_toOpen_iff.2 h) o) hr hs (by rw [one_mul, hr])

/-- Gluing thinnest strips to the incoming boundaries of a surface does not change its section. -/
theorem glues_strip_left {x : TwistedSimplex (det K d α β) n e}
    {s : TwistedSimplex (det K d α α) n 0} (hs : s.IsStrip (.refl α.1)) {j}
    (h : OpenClosedFamily.IsComposite s.1 x.1 x.1 j (fun _ p => p)) :
    Glues s x x j (fun _ p => p) := by
  obtain ⟨o, r, hr⟩ := x.exists_line_eq
  obtain ⟨h', hs⟩ := hs.line_eq
  exact glues_of_line_eq ((SurfaceFamily.detOrientationTheory L).glues_one_left h'
    (OpenClosedFamily.isComposite_toOpen_iff.2 h) o) hs hr (by rw [mul_one, hr])

end TwistedSimplex

end StatementNotions.OpenModuli
