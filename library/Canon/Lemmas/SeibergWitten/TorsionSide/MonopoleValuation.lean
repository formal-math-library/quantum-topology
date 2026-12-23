/-
The valuation of the torus system given by counts of monopoles on manifolds with ends.
-/
import Canon.Lemmas.GroupRing.ConeSeries.LocalSeries
import Canon.Lemmas.GroupRing.ConeSeries.Product
import Canon.Lemmas.SeibergWitten.TorsionSide.Capping

/-!
# The monopole valuation

Regular data on a manifold with torus ends have a real class and monopoles with classes in first
homology and signs, finitely many below each level.  If every admissible class has data, the
counts persist to nearby classes, their push-forward along an integral class is canonical, and
on cappings to closed manifolds they obey the rules of long necks, then the counts are a
valuation of the torus system: the rules on pieces with ends follow since series on a cone of
classes are determined by their push-forwards along it.

## Main definitions

* `SeibergWitten.TorsionSide.MonopoleCounts`: the counts and their rules.
* `SeibergWitten.TorsionSide.MonopoleCounts.valuation`: the valuation.

## Main results

* `SeibergWitten.TorsionSide.MonopoleCounts.valuation_series_eq`: it is the count of any datum
  of the class.
-/

open Filter Topology GroupRing AddMonoidAlgebra Module

noncomputable section

namespace SeibergWitten.TorsionSide

variable {K : Comparison}

/-- The class in coordinates of an integral class. -/
def intClass {P : TorusManifold} {n : ℕ} (b : Basis (Fin n) ℤ P.H) (α : P.H →+ ℤ) : Fin n → ℝ :=
  fun i => (α (b i) : ℝ)

/-- The level of an integral class is the class itself. -/
theorem constr_intClass {P : TorusManifold} {n : ℕ} (b : Basis (Fin n) ℤ P.H) (α : P.H →+ ℤ)
    (h : P.H) : b.constr ℤ (intClass b α) h = (α h : ℝ) := by
  have : b.constr ℤ (intClass b α) = ((Int.castAddHom ℝ).comp α).toIntLinearMap := b.ext fun i => by
    rw [Basis.constr_basis]; rfl
  exact DFunLike.congr_fun this h

/-- The sets of classes on which an admissible class does not vanish: those of each end torus,
and all of them. -/
def testClasses (P : TorusManifold) : Option (Fin P.numEnds) → Set P.H
  | none => Set.univ
  | some i => Set.range fun c => P.classMap (SingularHomology.integralH1.map (P.torus i) c)

/-- Counts of monopoles on the pieces of the geometric torus system, with the rules which make
them a valuation.  The zero class of a piece without ends is not asked to have data: for first
Betti number one the two sides of this wall have different series.  A closed component of a
disconnected piece would bring the wall back, so decorations should exist only on connected
manifolds. -/
structure MonopoleCounts (K : Comparison) where
  /-- The rank of the first homology of a piece. -/
  rank : K.Piece → ℕ
  /-- A basis of it. -/
  basis : ∀ P : K.Piece, Basis (Fin (rank P)) ℤ P.manifold.H
  /-- The regular data on a piece. -/
  Datum : K.Piece → Type
  /-- The real class of a datum. -/
  cl : ∀ {P}, Datum P → Fin (rank P) → ℝ
  /-- The monopoles of a datum up to gauge. -/
  Zero : ∀ {P}, Datum P → Type
  /-- The class of a monopole. -/
  cls : ∀ {P} {d : Datum P}, Zero d → P.manifold.H
  /-- The sign of a monopole. -/
  sgn : ∀ {P} {d : Datum P}, Zero d → ℤ
  /-- There are finitely many monopoles below each level. -/
  finite_le : ∀ {P} (d : Datum P) (k : ℝ),
    {z : Zero d | (basis P).constr ℤ (cl d) (cls z) ≤ k}.Finite
  /-- Every admissible class has data. -/
  exists_datum : ∀ P (x : Fin (rank P) → ℝ),
    (∀ i, ∃ g ∈ testClasses P.manifold i, (basis P).constr ℤ x g ≠ 0) → ∃ d : Datum P, cl d = x
  /-- Below each level the counts persist to nearby classes. -/
  persists : ∀ {P} (d : Datum P) (k : ℝ), ∀ᶠ x in 𝓝 (cl d), ∃ d' : Datum P, cl d' = x ∧
    ∀ h, (basis P).constr ℤ x h ≤ k →
      mapSeries (cls (d := d')) sgn h =
        if (basis P).constr ℤ (cl d) h ≤ k + 1 then mapSeries (cls (d := d)) sgn h else 0
  /-- The push-forward along an integral class does not depend on the datum. -/
  push_eq : ∀ {P} (n : Fin (rank P) → ℤ) (c : ℝ) (d d' : Datum P), 0 < c →
    cl d = c • (fun i => (n i : ℝ)) → cl d' = cl d →
      mapSeries ((basis P).constr ℤ n) (mapSeries (cls (d := d)) sgn) =
        mapSeries ((basis P).constr ℤ n) (mapSeries (cls (d := d')) sgn)
  /-- An admissible class of a piece with ends extends over a filling with core of non-zero
  level. -/
  exists_fill : ∀ (P : K.Piece) (α : P.manifold.H →+ ℤ), P.manifold.IsAdmissible α →
    0 < P.manifold.numEnds → ∃ (M : K.Piece) (f : K.Fill P M) (β : M.manifold.H →+ ℤ),
      β.comp f.filling.inclH = α ∧ β f.filling.core ≠ 0
  /-- A piece capped by solid tori: on long necks its series is the product of the factor of the
  cores with that of the closed manifold. -/
  cap : ∀ {E} (c : K.Capping E) (β : c.closed.manifold.H →+ ℤ) (d₀ : Datum E)
    (d : Datum c.closed), E.manifold.IsAdmissible (β.comp c.incl) →
    cl d₀ = intClass (basis E) (β.comp c.incl) → cl d = intClass (basis c.closed) β →
      mapSeries c.incl (mapSeries (cls (d := d₀)) sgn) =
        seriesAction c.factor (mapSeries (cls (d := d)) sgn)
  /-- A glued piece capped by solid tori: some data of the sides, with one geometry on the seams,
  have on long necks the product of their series in place of that of the glued piece. -/
  cap_glue : ∀ {E₁ E₂ M} (f : K.Glue E₁ E₂ M) (c : K.Capping M)
    (β : c.closed.manifold.H →+ ℤ) (d : Datum c.closed),
    E₁.manifold.IsAdmissible ((β.comp c.incl).comp f.gluing.inclH₁) →
    E₂.manifold.IsAdmissible ((β.comp c.incl).comp f.gluing.inclH₂) →
    M.manifold.IsAdmissible (β.comp c.incl) →
    cl d = intClass (basis c.closed) β → ∃ (d₁ : Datum E₁) (d₂ : Datum E₂),
      cl d₁ = intClass (basis E₁) ((β.comp c.incl).comp f.gluing.inclH₁) ∧
      cl d₂ = intClass (basis E₂) ((β.comp c.incl).comp f.gluing.inclH₂) ∧
      mapSeries c.incl (seriesAction (single f.shift (f.sign : ℤ))
        (mapSeries (f.gluing.inclH₁.coprod f.gluing.inclH₂)
          (prodSeries (mapSeries (cls (d := d₁)) sgn) (mapSeries (cls (d := d₂)) sgn)))) =
        seriesAction c.factor (mapSeries (cls (d := d)) sgn)

namespace MonopoleCounts

variable (D : MonopoleCounts K) {P E E₁ E₂ M : K.Piece}

/-- The series of a datum. -/
def datumSeries (d : D.Datum P) : P.manifold.H → ℤ :=
  mapSeries (D.cls (d := d)) D.sgn

/-- A coefficient of the series is the signed number of monopoles of the class. -/
theorem datumSeries_apply (d : D.Datum P) (h : P.manifold.H) :
    D.datumSeries d h = ∑ᶠ z : {z : D.Zero d // D.cls z = h}, D.sgn z.1 :=
  (finsum_subtype_eq_finsum_cond (fun z => D.cls z = h)).symm

/-- Its terms are finitely many below each real level. -/
theorem finite_support_datumSeries_le (d : D.Datum P) (k : ℝ) :
    {h | D.datumSeries d h ≠ 0 ∧ (D.basis P).constr ℤ (D.cl d) h ≤ k}.Finite :=
  ((D.finite_le d k).image D.cls).subset fun h hh => by
    obtain ⟨z, -, rfl⟩ := exists_of_mapSeries_ne_zero hh.1
    exact ⟨z, hh.2, rfl⟩

/-- **The series only depends on the class.** -/
theorem datumSeries_eq_of_cl_eq {d d' : D.Datum P} (h : D.cl d = D.cl d') :
    D.datumSeries d = D.datumSeries d' :=
  series_eq_of_class_eq (D.basis P) (f := D.datumSeries) D.finite_support_datumSeries_le
    D.persists (fun n c => D.push_eq n c) h

/-- An admissible integral class has data. -/
theorem exists_datum_intClass {α : P.manifold.H →+ ℤ} (hα : P.manifold.IsAdmissible α) :
    ∃ d : D.Datum P, D.cl d = intClass (D.basis P) α :=
  D.exists_datum P _ fun i => by
    match i with
    | none =>
      obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 hα.1
      exact ⟨g, Set.mem_univ _, by rw [constr_intClass]; exact_mod_cast hg⟩
    | some i =>
      obtain ⟨c, hc⟩ := hα.2 i
      exact ⟨_, ⟨c, rfl⟩, by rw [constr_intClass]; exact_mod_cast hc⟩

open Classical in
/-- The series of a piece at a class. -/
def series (P : K.Piece) (α : P.manifold.H →+ ℤ) : P.manifold.H → ℤ :=
  if h : P.manifold.IsAdmissible α then D.datumSeries (D.exists_datum_intClass h).choose else 0

/-- It is the series of any datum of the class. -/
theorem series_eq_datumSeries {α : P.manifold.H →+ ℤ} (hα : P.manifold.IsAdmissible α)
    {d : D.Datum P} (hd : D.cl d = intClass (D.basis P) α) : D.series P α = D.datumSeries d := by
  rw [series, dif_pos hα]
  exact D.datumSeries_eq_of_cl_eq ((D.exists_datum_intClass hα).choose_spec.trans hd.symm)

/-- Below each integral level there are finitely many monopoles of a datum of an integral
class. -/
theorem finite_cls_le {α : P.manifold.H →+ ℤ} {d : D.Datum P}
    (hd : D.cl d = intClass (D.basis P) α) (k : ℤ) :
    {z : D.Zero d | α (D.cls z) ≤ k}.Finite :=
  (D.finite_le d k).subset fun z hz => by
    rw [Set.mem_ofPred_eq, hd, constr_intClass]
    exact_mod_cast hz

/-- The series is finite below. -/
theorem isFiniteBelow_series {α : P.manifold.H →+ ℤ} (hα : P.manifold.IsAdmissible α) :
    IsFiniteBelow α (D.series P α) := by
  obtain ⟨d, hd⟩ := D.exists_datum_intClass hα
  rw [D.series_eq_datumSeries hα hd]
  exact IsFiniteBelow.mapSeries (π := D.cls) (ψ := α)
    fun k => (D.finite_cls_le hd k).subset fun z hz => hz.2

/-- The series is the same for classes joined by a segment of admissible classes. -/
theorem series_eq {α β : P.manifold.H →+ ℤ}
    (h : ∀ m n : ℕ, m ≠ 0 ∨ n ≠ 0 → P.manifold.IsAdmissible (m • α + n • β)) :
    D.series P α = D.series P β := by
  have hα : P.manifold.IsAdmissible α := by simpa using h 1 0 (Or.inl one_ne_zero)
  have hβ : P.manifold.IsAdmissible β := by simpa using h 0 1 (Or.inr one_ne_zero)
  obtain ⟨d, hd⟩ := D.exists_datum_intClass hα
  obtain ⟨d', hd'⟩ := D.exists_datum_intClass hβ
  rw [D.series_eq_datumSeries hα hd, D.series_eq_datumSeries hβ hd']
  refine series_eq_of_admissible_segment (D.basis P) (f := D.datumSeries)
    D.finite_support_datumSeries_le D.persists (fun n c => D.push_eq n c)
    (testClasses P.manifold) α β (fun m n hmn i => ?_) (D.exists_datum P) hd hd'
  match i with
  | none =>
    obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 (h m n hmn).1
    exact ⟨g, Set.mem_univ _, hg⟩
  | some i =>
    obtain ⟨c, hc⟩ := (h m n hmn).2 i
    exact ⟨_, ⟨c, rfl⟩, hc⟩

include D in
/-- **Series of one piece agree when their push-forwards along a cone of classes do.** -/
theorem series_ext {U : Set (P.manifold.H →+ ℤ)} (hU : IsOpenCone U) (hne : U.Nonempty)
    {X Y : P.manifold.H → ℤ} (hX : ∀ φ ∈ U, IsFiniteBelow φ X)
    (hY : ∀ φ ∈ U, IsFiniteBelow φ Y) (hadm : ∀ φ ∈ U, P.manifold.IsAdmissible φ)
    (h : ∀ φ ∈ U, ∀ (c : K.Capping P) (β : c.closed.manifold.H →+ ℤ), β.comp c.incl = φ →
      mapSeries c.incl X = mapSeries c.incl Y) :
    X = Y := by
  have := Module.Free.of_basis (D.basis P)
  have := Module.Finite.of_basis (D.basis P)
  refine eq_of_forall_mapSeries_eq hU hne hX hY fun φ hφ => ?_
  obtain ⟨c, β, rfl⟩ := Comparison.exists_capping D.exists_fill P φ (hadm φ hφ)
  have e : ∀ Z : P.manifold.H → ℤ, IsFiniteBelow (β.comp c.incl) Z →
      mapSeries (β.comp c.incl) Z = mapSeries β (mapSeries c.incl Z) := fun Z hZ =>
    (mapSeries_comp (π := c.incl) (ρ := β) fun b =>
      hZ.finite_fibre_of_factor (π := β.comp c.incl) (ψ := id) b).symm
  rw [e X (hX _ hφ), e Y (hY _ hφ), h _ hφ c β rfl]

/-- The series of a capped piece from that of the closed one. -/
theorem mapSeries_capping_incl (c : K.Capping P) (β : c.closed.manifold.H →+ ℤ)
    (h : P.manifold.IsAdmissible (β.comp c.incl)) :
    mapSeries c.incl (D.series P (β.comp c.incl)) =
      seriesAction c.factor (D.series c.closed β) := by
  obtain ⟨d₀, hd₀⟩ := D.exists_datum_intClass h
  obtain ⟨d, hd⟩ := D.exists_datum_intClass (c.isAdmissible_closed h)
  rw [D.series_eq_datumSeries h hd₀, D.series_eq_datumSeries (c.isAdmissible_closed h) hd]
  exact D.cap c β d₀ d h hd₀ hd

/-- **The filling rule.** -/
theorem mapSeries_fillIncl (f : K.Fill E M) (α : M.manifold.H →+ ℤ)
    (h : E.manifold.IsAdmissible (α.comp f.filling.inclH)) :
    mapSeries f.filling.inclH (D.series E (α.comp f.filling.inclH)) =
      seriesAction (single f.shift (f.sign : ℤ) * (single f.filling.core 1 - 1))
        (D.series M α) := by
  obtain ⟨U, hU, hα, hseg⟩ := h.exists_isOpenCone
  set V : Set (M.manifold.H →+ ℤ) := {φ | φ.comp f.filling.inclH ∈ U}
  have hV : IsOpenCone V := fun φ hφ ψ =>
    (hU _ hφ (ψ.comp f.filling.inclH)).mono fun N hN => hN
  have hE : ∀ φ ∈ V, E.manifold.IsAdmissible (φ.comp f.filling.inclH) := fun φ hφ => by
    simpa using hseg _ hφ 0 1 (Or.inr one_ne_zero)
  have hM : ∀ φ ∈ V, M.manifold.IsAdmissible φ := fun φ hφ =>
    ((f.filling.isAdmissible_comp_iff φ).1 (hE φ hφ)).1
  have eE : ∀ φ ∈ V, D.series E (α.comp f.filling.inclH) =
      D.series E (φ.comp f.filling.inclH) := fun φ hφ => D.series_eq (hseg _ hφ)
  have eM : ∀ φ ∈ V, D.series M α = D.series M φ := fun φ hφ =>
    D.series_eq fun m n hmn =>
      ((f.filling.isAdmissible_comp_iff (m • α + n • φ)).1 (hseg _ hφ m n hmn)).1
  have fE : ∀ φ ∈ V, IsFiniteBelow (φ.comp f.filling.inclH)
      (D.series E (α.comp f.filling.inclH)) := fun φ hφ => by
    rw [eE φ hφ]
    exact D.isFiniteBelow_series (hE φ hφ)
  have fM : ∀ φ ∈ V, IsFiniteBelow φ (D.series M α) := fun φ hφ => by
    rw [eM φ hφ]
    exact D.isFiniteBelow_series (hM φ hφ)
  refine D.series_ext hV ⟨α, hα⟩ (fun φ hφ => IsFiniteBelow.mapSeries (fE φ hφ))
    (fun φ hφ => (fM φ hφ).seriesAction _) hM fun φ hφ c β hβ => ?_
  subst hβ
  rw [mapSeries_seriesAction (ψ := β) (fM _ hφ), eM _ hφ,
    D.mapSeries_capping_incl c β (hM _ hφ),
    mapSeries_comp fun b => (fE _ hφ).finite_fibre_of_factor
      (π := fun x => c.incl (f.filling.inclH x)) (ψ := β) b, eE _ hφ]
  have key : mapSeries (fun x => c.incl (f.filling.inclH x))
      (D.series E ((β.comp c.incl).comp f.filling.inclH)) =
      seriesAction (mapDomain c.incl
          (single f.shift (f.sign : ℤ) * (single f.filling.core 1 - 1)) * c.factor)
        (D.series c.closed β) := D.mapSeries_capping_incl (.cons f c) β (hE _ hφ)
  rw [key, map_mul]
  rfl

/-- **The gluing rule.** -/
theorem series_glue (f : K.Glue E₁ E₂ M) (α : M.manifold.H →+ ℤ)
    (h₁ : E₁.manifold.IsAdmissible (α.comp f.gluing.inclH₁))
    (h₂ : E₂.manifold.IsAdmissible (α.comp f.gluing.inclH₂)) :
    D.series M α = seriesAction (single f.shift (f.sign : ℤ))
      (mapSeries (f.gluing.inclH₁.coprod f.gluing.inclH₂)
        (prodSeries (D.series E₁ (α.comp f.gluing.inclH₁))
          (D.series E₂ (α.comp f.gluing.inclH₂)))) := by
  obtain ⟨U₁, hU₁, hα₁, hseg₁⟩ := h₁.exists_isOpenCone
  obtain ⟨U₂, hU₂, hα₂, hseg₂⟩ := h₂.exists_isOpenCone
  set V : Set (M.manifold.H →+ ℤ) :=
    {φ | φ.comp f.gluing.inclH₁ ∈ U₁} ∩ {φ | φ.comp f.gluing.inclH₂ ∈ U₂}
  have hV : IsOpenCone V := IsOpenCone.inter
    (fun φ hφ ψ => (hU₁ _ hφ (ψ.comp f.gluing.inclH₁)).mono fun N hN => hN)
    (fun φ hφ ψ => (hU₂ _ hφ (ψ.comp f.gluing.inclH₂)).mono fun N hN => hN)
  have a₁ : ∀ φ ∈ V, E₁.manifold.IsAdmissible (φ.comp f.gluing.inclH₁) := fun φ hφ => by
    simpa using hseg₁ _ hφ.1 0 1 (Or.inr one_ne_zero)
  have a₂ : ∀ φ ∈ V, E₂.manifold.IsAdmissible (φ.comp f.gluing.inclH₂) := fun φ hφ => by
    simpa using hseg₂ _ hφ.2 0 1 (Or.inr one_ne_zero)
  have hM : ∀ φ ∈ V, M.manifold.IsAdmissible φ := fun φ hφ =>
    f.gluing.isAdmissible_of_comp φ (a₁ φ hφ) (a₂ φ hφ)
  have e₁ : ∀ φ ∈ V, D.series E₁ (α.comp f.gluing.inclH₁) =
      D.series E₁ (φ.comp f.gluing.inclH₁) := fun φ hφ => D.series_eq (hseg₁ _ hφ.1)
  have e₂ : ∀ φ ∈ V, D.series E₂ (α.comp f.gluing.inclH₂) =
      D.series E₂ (φ.comp f.gluing.inclH₂) := fun φ hφ => D.series_eq (hseg₂ _ hφ.2)
  have eM : ∀ φ ∈ V, D.series M α = D.series M φ := fun φ hφ => D.series_eq fun m n hmn =>
    f.gluing.isAdmissible_of_comp _ (hseg₁ _ hφ.1 m n hmn) (hseg₂ _ hφ.2 m n hmn)
  have fM : ∀ φ ∈ V, IsFiniteBelow φ (D.series M α) := fun φ hφ => by
    rw [eM φ hφ]
    exact D.isFiniteBelow_series (hM φ hφ)
  have fprod : ∀ φ ∈ V, IsFiniteBelow φ (seriesAction (single f.shift (f.sign : ℤ))
      (mapSeries (f.gluing.inclH₁.coprod f.gluing.inclH₂)
        (prodSeries (D.series E₁ (α.comp f.gluing.inclH₁))
          (D.series E₂ (α.comp f.gluing.inclH₂))))) := fun φ hφ => by
    rw [e₁ φ hφ, e₂ φ hφ]
    refine (IsFiniteBelow.mapSeries ?_).seriesAction _
    have := (D.isFiniteBelow_series (a₁ φ hφ)).prodSeries (D.isFiniteBelow_series (a₂ φ hφ))
    simpa [map_add] using this
  refine D.series_ext hV ⟨α, hα₁, hα₂⟩ fM fprod hM fun φ hφ c β hβ => ?_
  subst hβ
  obtain ⟨d, hd⟩ := D.exists_datum_intClass (c.isAdmissible_closed (hM _ hφ))
  obtain ⟨d₁, d₂, hd₁, hd₂, key⟩ := D.cap_glue f c β d (a₁ _ hφ) (a₂ _ hφ) (hM _ hφ) hd
  rw [eM _ hφ, e₁ _ hφ, e₂ _ hφ, D.mapSeries_capping_incl c β (hM _ hφ),
    D.series_eq_datumSeries (a₁ _ hφ) hd₁, D.series_eq_datumSeries (a₂ _ hφ) hd₂,
    D.series_eq_datumSeries (c.isAdmissible_closed (hM _ hφ)) hd]
  exact key.symm

/-- **The monopole valuation** of the geometric torus system. -/
def valuation : Valuation (geometricSystem K) where
  series E α := D.series E α
  isFiniteBelow hα := D.isFiniteBelow_series hα
  series_eq h := D.series_eq h
  mapSeries_fillIncl f α h := D.mapSeries_fillIncl f α h
  series_glue f α h₁ h₂ := D.series_glue f α h₁ h₂

/-- **The valuation is the count of any datum of the class.** -/
theorem valuation_series_eq {α : P.manifold.H →+ ℤ} (hα : P.manifold.IsAdmissible α)
    {d : D.Datum P} (hd : D.cl d = intClass (D.basis P) α) (h : P.manifold.H) :
    D.valuation.series P α h = ∑ᶠ z : {z : D.Zero d // D.cls z = h}, D.sgn z.1 :=
  (congrFun (D.series_eq_datumSeries hα hd) h).trans (D.datumSeries_apply d h)

end MonopoleCounts

end SeibergWitten.TorsionSide
