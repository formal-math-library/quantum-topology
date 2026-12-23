import Canon.AlgebraicTopology.Spectrum.Equivariant.Shift.Kit
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Existence
import Canon.Lemmas.OrthogonalSpectrum.Hom

/-!
# The telescope of a sequence of orthogonal spectra

The telescope of `W₀ → W₁ → ⋯` consists of the points `(s, x)` with a height `s ≥ k` and `x ∈ Wₖ`,
where a point may be moved along the sequence up to its height, and all base points are identified.

## Main definitions

* `OrthogonalSpectrum.telescope`: the telescope, a functor.
* `OrthogonalSpectrum.toTelescope`: the map `Wₖ → T` at height `k`.
-/

open CategoryTheory OnePoint Topology

noncomputable section

namespace OrthogonalSpectrum

variable {W W' : ℕ ⥤ OrthogonalSpectrum.{0}} {n m : ℕ}

variable (W n) in
/-- The points `(s, x)` with `s ≥ k` and `x` in the level `n` of `Wₖ`. -/
abbrev TelescopePiece (k : ℕ) : Type :=
  {q : ℝ × (W.obj k).X n // (k : ℝ) ≤ q.1}

variable (W n) in
/-- The identifications of the telescope. -/
inductive TelescopeRel : (Σ k, TelescopePiece W n k) → (Σ k, TelescopePiece W n k) → Prop
  | up {k l : ℕ} (h : k ≤ l) (s : ℝ) (x : (W.obj k).X n) (hk : (k : ℝ) ≤ s) (hl : (l : ℝ) ≤ s) :
      TelescopeRel ⟨k, (s, x), hk⟩ ⟨l, (s, (W.map (homOfLE h)).f n x), hl⟩
  | base {k l : ℕ} (s t : ℝ) (hs : (k : ℝ) ≤ s) (ht : (l : ℝ) ≤ t) :
      TelescopeRel ⟨k, (s, (W.obj k).base n), hs⟩ ⟨l, (t, (W.obj l).base n), ht⟩

variable (W n) in
/-- The level `n` of the telescope. -/
def TelescopeLevel : Type := Quot (TelescopeRel W n)

namespace TelescopeLevel

instance : TopologicalSpace (TelescopeLevel W n) :=
  inferInstanceAs (TopologicalSpace (Quot (TelescopeRel W n)))

/-- The point `(s, x)` with `x ∈ Wₖ`. -/
def mk (k : ℕ) (s : ℝ) (x : (W.obj k).X n) (h : (k : ℝ) ≤ s) : TelescopeLevel W n :=
  Quot.mk _ ⟨k, (s, x), h⟩

theorem mk_up {k l : ℕ} (h : k ≤ l) {s : ℝ} (x : (W.obj k).X n) (hk : (k : ℝ) ≤ s)
    (hl : (l : ℝ) ≤ s) : mk l s ((W.map (homOfLE h)).f n x) hl = mk k s x hk :=
  (Quot.sound (.up h s x hk hl)).symm

theorem mk_base {k l : ℕ} {s t : ℝ} (hs : (k : ℝ) ≤ s) (ht : (l : ℝ) ≤ t) :
    mk k s ((W.obj k).base n) hs = mk l t ((W.obj l).base n) ht :=
  Quot.sound (.base s t hs ht)

theorem ind {P : TelescopeLevel W n → Prop} (h : ∀ k s x hk, P (mk k s x hk)) (p) : P p := by
  obtain ⟨⟨k, ⟨s, x⟩, hk⟩⟩ := p
  exact h k s x hk

theorem continuous_mk {Z : Type*} [TopologicalSpace Z] {k : ℕ} {f : Z → ℝ} {g : Z → (W.obj k).X n}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ z, (k : ℝ) ≤ f z) :
    Continuous fun z => mk k (f z) (g z) (h z) :=
  continuous_quot_mk.comp (continuous_sigmaMk.comp ((hf.prodMk hg).subtype_mk h))

/-- A map on the product of the telescope with a locally compact space is continuous when it is so
on the pieces. -/
theorem continuous_prod {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]
    [LocallyCompactSpace P] {f : TelescopeLevel W n × P → Z}
    (h : ∀ k, Continuous fun q : TelescopePiece W n k × P => f (mk k q.1.1.1 q.1.1.2 q.1.2, q.2)) :
    Continuous f :=
  isQuotientMap_quot_mk.continuous_lift_prod_left
    (ComplementaryLemmas.OrthogonalSmash.continuous_sigma_prod h)

/-- The map of telescopes of a compatible family of based maps. -/
def map (φ : ∀ k, (W.obj k).X n → (W'.obj k).X m)
    (hφ : ∀ {k l : ℕ} (h : k ≤ l) (x : (W.obj k).X n),
      φ l ((W.map (homOfLE h)).f n x) = (W'.map (homOfLE h)).f m (φ k x))
    (hb : ∀ k, φ k ((W.obj k).base n) = (W'.obj k).base m) :
    TelescopeLevel W n → TelescopeLevel W' m :=
  Quot.lift (fun p => mk p.1 p.2.1.1 (φ _ p.2.1.2) p.2.2) (by
    rintro _ _ (⟨h, s, x, hk, hl⟩ | ⟨s, t, hs, ht⟩)
    · dsimp only
      rw [hφ, mk_up]
    · dsimp only
      rw [hb, hb]
      exact mk_base _ _)

theorem continuous_map {P : Type*} [TopologicalSpace P] [LocallyCompactSpace P]
    (φ : P → ∀ k, (W.obj k).X n → (W'.obj k).X m)
    (hφ : ∀ p {k l : ℕ} (h : k ≤ l) (x : (W.obj k).X n),
      φ p l ((W.map (homOfLE h)).f n x) = (W'.map (homOfLE h)).f m (φ p k x))
    (hb : ∀ p k, φ p k ((W.obj k).base n) = (W'.obj k).base m)
    (hc : ∀ k, Continuous fun q : (W.obj k).X n × P => φ q.2 k q.1) :
    Continuous fun q : TelescopeLevel W n × P => map (φ q.2) (hφ q.2) (hb q.2) q.1 :=
  continuous_prod fun k => continuous_mk (f := fun q : TelescopePiece W n k × P => q.1.1.1)
    (by fun_prop) ((hc k).comp ((continuous_snd.comp (continuous_subtype_val.comp
      continuous_fst)).prodMk continuous_snd)) fun q => q.1.2

end TelescopeLevel

open TelescopeLevel

variable (W) in
/-- The telescope of a sequence of orthogonal spectra. -/
def telescopeObj : OrthogonalSpectrum.{0} where
  X := TelescopeLevel W
  base n := mk 0 0 ((W.obj 0).base n) Nat.cast_zero.le
  act n A := map (fun k => (W.obj k).act n A) (fun h x => ((W.map (homOfLE h)).f_act n A x).symm)
    fun k => (W.obj k).act_base n A
  σ n m k h p v := map (fun j x => (W.obj j).σ n m k h x v)
    (fun h' x => ((W.map (homOfLE h')).f_σ n m k h x v).symm)
    (fun j => (W.obj j).σ_base n m k h v) p
  act_one n p := by
    induction p using TelescopeLevel.ind with
    | h k s x hk => exact congrArg (mk k s · hk) ((W.obj k).act_one n x)
  act_mul n A B p := by
    induction p using TelescopeLevel.ind with
    | h k s x hk => exact congrArg (mk k s · hk) ((W.obj k).act_mul n A B x)
  act_base n A := congrArg (mk 0 0 · _) ((W.obj 0).act_base n A)
  continuous_act n := by
    have := ShiftBuild.locallyCompactSpace_orthogonalGroup n
    exact (TelescopeLevel.continuous_map (fun A k => (W.obj k).act n A)
      (fun A _ _ h x => ((W.map (homOfLE h)).f_act n A x).symm) (fun A k => (W.obj k).act_base n A)
      fun k => ((W.obj k).continuous_act n).comp continuous_swap).comp continuous_swap
  continuous_σ n m k h := TelescopeLevel.continuous_map (fun v j x => (W.obj j).σ n m k h x v)
    (fun v _ _ h' x => ((W.map (homOfLE h')).f_σ n m k h x v).symm)
    (fun v j => (W.obj j).σ_base n m k h v) fun j => (W.obj j).continuous_σ n m k h
  σ_base n m k h v := congrArg (mk 0 0 · _) ((W.obj 0).σ_base n m k h v)
  σ_infty n m k h p := by
    induction p using TelescopeLevel.ind with
    | h j s x hj =>
      exact (congrArg (mk j s · hj) ((W.obj j).σ_infty n m k h x)).trans (mk_base _ _)
  σ_zero n p := by
    induction p using TelescopeLevel.ind with
    | h k s x hk => exact congrArg (mk k s · hk) ((W.obj k).σ_zero n x)
  σ_assoc n m p k l h₁ h₂ q a b := by
    induction q using TelescopeLevel.ind with
    | h j s x hj =>
      exact congrArg (mk j s · hj) ((W.obj j).σ_assoc n m p k l h₁ h₂ x a b)
  σ_equivariant n m k h A B C hC q v := by
    induction q using TelescopeLevel.ind with
    | h j s x hj =>
      exact congrArg (mk j s · hj) ((W.obj j).σ_equivariant n m k h A B C hC x v)

/-- The map of telescopes of a map of sequences. -/
def telescopeMap (τ : W ⟶ W') : telescopeObj W ⟶ telescopeObj W' where
  f n := map (fun k => (τ.app k).f n)
    (fun h x => congrArg (fun φ : W.obj _ ⟶ W'.obj _ => φ.f n x) (τ.naturality (homOfLE h)))
    fun k => (τ.app k).f_base n
  continuous_f n := (TelescopeLevel.continuous_map (P := Unit) (fun _ k => (τ.app k).f n)
    (fun _ _ _ h x => congrArg (fun φ : W.obj _ ⟶ W'.obj _ => φ.f n x) (τ.naturality (homOfLE h)))
    (fun _ k => (τ.app k).f_base n) fun k => ((τ.app k).continuous_f n).comp continuous_fst).comp
      (continuous_id.prodMk (continuous_const (y := ())))
  f_base n := congrArg (mk 0 0 · _) ((τ.app 0).f_base n)
  f_act n A p := by
    induction p using TelescopeLevel.ind with
    | h k s x hk => exact congrArg (mk k s · hk) ((τ.app k).f_act n A x)
  f_σ n m k h p v := by
    induction p using TelescopeLevel.ind with
    | h j s x hj => exact congrArg (mk j s · hj) ((τ.app j).f_σ n m k h x v)

/-- The telescope, as a functor. -/
def telescope : (ℕ ⥤ OrthogonalSpectrum.{0}) ⥤ OrthogonalSpectrum.{0} where
  obj := telescopeObj
  map := telescopeMap
  map_id W := OrthogonalGSpectrum.hom_ext_of_f_eq (funext fun n => funext fun p => by
    induction p using TelescopeLevel.ind with
    | h k s x hk => rfl)
  map_comp τ τ' := OrthogonalGSpectrum.hom_ext_of_f_eq (funext fun n => funext fun p => by
    induction p using TelescopeLevel.ind with
    | h k s x hk => rfl)

variable (W) in
/-- The map `Wₖ → T` at height `k`. -/
def toTelescope (k : ℕ) : W.obj k ⟶ telescope.obj W where
  f _ x := mk k k x le_rfl
  continuous_f _ := continuous_mk continuous_const continuous_id fun _ => le_rfl
  f_base _ := mk_base _ _
  f_act _ _ _ := rfl
  f_σ _ _ _ _ _ _ := rfl

end OrthogonalSpectrum
