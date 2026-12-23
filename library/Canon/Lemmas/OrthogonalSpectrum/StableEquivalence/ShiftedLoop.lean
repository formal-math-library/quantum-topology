import Canon.AlgebraicTopology.Spectrum.Diagram.StableEquivalence
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.Blocks
import Canon.Lemmas.OrthogonalSpectrum.Hom

/-!
# The shifted loop spectrum of an orthogonal spectrum

The spectrum `RX` has the levels `(RX)ₙ = ΩXₙ₊₁`. The orthogonal group `O(n)` acts on the last `n`
coordinates, and the structure maps are taken pointwise.

## Main definitions

* `OrthogonalSpectrum.shiftedLoop`: the functor `R`.
* `OrthogonalSpectrum.toShiftedLoop`: the natural map `X → RX`.
-/

open CategoryTheory OnePoint ComplementaryLemmas.OrthogonalSmash
open scoped Matrix

noncomputable section

namespace OrthogonalSpectrum

variable {X Y : OrthogonalSpectrum.{0}} {n m k l p q : ℕ}

/-- The loops of `Xₙ₊₁`. -/
abbrev LoopLevel (X : OrthogonalSpectrum.{0}) (n : ℕ) : Type :=
  SphereLoopSpace 1 (X.base (n + 1))

/-- A family of loops is continuous when its values are. -/
theorem continuous_loopLevel {Z : Type} [TopologicalSpace Z] {f : Z → LoopLevel X n}
    (h : Continuous fun p : Z × OnePoint (Fin 1 → ℝ) => (f p.1).1 p.2) : Continuous f :=
  (ContinuousMap.continuous_of_continuous_uncurry _ h).subtype_mk fun z => (f z).2

theorem continuous_loopLevel_eval {Z : Type} [TopologicalSpace Z] {f : Z → LoopLevel X n}
    {g : Z → OnePoint (Fin 1 → ℝ)} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => (f z).1 (g z) :=
  (continuous_subtype_val.comp hf).eval hg

variable (X) in
/-- The shifted loop spectrum `RX`, `(RX)ₙ = ΩXₙ₊₁`. -/
def loopSpectrum : OrthogonalSpectrum.{0} where
  X := LoopLevel X
  base n := ⟨.const _ (X.base (n + 1)), rfl⟩
  act n A ω := ⟨⟨fun s => X.act (n + 1) (blockSum (Nat.add_comm 1 n) 1 A) (ω.1 s),
      (X.continuous_act _).comp (continuous_const.prodMk ω.1.continuous)⟩,
    (congrArg _ ω.2).trans (X.act_base _ _)⟩
  σ n m k h ω v := ⟨⟨fun s => X.σ (n + 1) m (k + 1) (by omega) (ω.1 s) v,
      (X.continuous_σ (n + 1) m (k + 1) (by omega)).comp
        (ω.1.continuous.prodMk continuous_const)⟩,
    (congrArg (X.σ _ m _ _ · v) ω.2).trans (X.σ_base _ _ _ _ _)⟩
  act_one n ω := Subtype.ext (ContinuousMap.ext fun s => by
    change X.act _ _ _ = _
    rw [blockSum_one, X.act_one])
  act_mul n A B ω := Subtype.ext (ContinuousMap.ext fun s => by
    change X.act _ _ _ = X.act _ _ (X.act _ _ _)
    rw [← X.act_mul, ← blockSum_mul, one_mul])
  act_base n A := Subtype.ext (ContinuousMap.ext fun s => X.act_base _ _)
  continuous_act n := continuous_loopLevel ((X.continuous_act _).comp
    (((continuous_blockSum _).comp (continuous_const.prodMk continuous_fst.fst)).prodMk
      (continuous_loopLevel_eval continuous_fst.snd continuous_snd)))
  continuous_σ n m k h := continuous_loopLevel ((X.continuous_σ _ _ _ _).comp
    ((continuous_loopLevel_eval continuous_fst.fst continuous_snd).prodMk continuous_fst.snd))
  σ_base n m k h v := Subtype.ext (ContinuousMap.ext fun s => X.σ_base _ _ _ _ _)
  σ_infty n m k h ω := Subtype.ext (ContinuousMap.ext fun s => X.σ_infty _ _ _ _ _)
  σ_zero n ω := Subtype.ext (ContinuousMap.ext fun s => X.σ_zero _ _)
  σ_assoc n m p k l h₁ h₂ ω a b := Subtype.ext (ContinuousMap.ext fun s =>
    X.σ_assoc _ _ _ _ _ _ _ _ _ _)
  σ_equivariant n m k h A B C hC ω v := Subtype.ext (ContinuousMap.ext fun s => by
    obtain rfl : C = blockSum h A B := Subtype.ext hC
    exact (X.σ_equivariant (n + 1) m (k + 1) (by omega) _ B _ rfl _ _).trans
      (congrArg (X.act _ · _) (blockSum_blockSum _ _ _ _ _ _ _)))

/-- The loops one level up of a map of spectra. -/
def loopSpectrumMap (f : X ⟶ Y) : loopSpectrum X ⟶ loopSpectrum Y where
  f n ω := ⟨⟨fun s => f.f (n + 1) (ω.1 s), (f.continuous_f _).comp ω.1.continuous⟩,
    (congrArg _ ω.2).trans (f.f_base _)⟩
  continuous_f _ := continuous_loopLevel ((f.continuous_f _).comp
    (continuous_loopLevel_eval continuous_fst continuous_snd))
  f_base _ := Subtype.ext (ContinuousMap.ext fun _ => f.f_base _)
  f_act _ _ _ := Subtype.ext (ContinuousMap.ext fun _ => f.f_act _ _ _)
  f_σ _ _ _ _ _ _ := Subtype.ext (ContinuousMap.ext fun _ => f.f_σ _ _ _ _ _ _)

/-- The functor `X ↦ RX`. -/
def shiftedLoop : OrthogonalSpectrum.{0} ⥤ OrthogonalSpectrum.{0} where
  obj := loopSpectrum
  map := loopSpectrumMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The exchange of the last coordinate with the others, `(z, s) ↦ (s, z)`. -/
abbrev lastToFront (n : ℕ) : Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  exchange 0 n 1 (by omega)

theorem σ_join (X : OrthogonalSpectrum.{0}) (h₁ : n + m = k) (h₂ : k + p = l) (h₃ : m + p = q)
    (x : X.X n) (a : Fin m → ℝ) (b : Fin p → ℝ) :
    X.σ k p l h₂ (X.σ n m k h₁ x a) b = X.σ n q l (by omega) x (join h₃ a b) := by
  subst h₃
  exact X.σ_assoc n m p k l h₁ h₂ x a b

theorem σ_mulVec (X : OrthogonalSpectrum.{0}) (h : n + m = k) (x : X.X n)
    (B : Matrix.orthogonalGroup (Fin m) ℝ) (a : Fin m → ℝ) :
    X.σ n m k h x (B.1 *ᵥ a) = X.act k (blockSum h 1 B) (X.σ n m k h x a) := by
  rw [← X.σ_equivariant n m k h 1 B _ rfl, X.act_one]
  rfl

/-- Two suspension coordinates may be added in either order, up to an exchange. -/
theorem σ_σ_comm (X : OrthogonalSpectrum.{0}) (h : n + m = k) (x : X.X n)
    (v : OnePoint (Fin m → ℝ)) (s : OnePoint (Fin 1 → ℝ)) :
    X.act (k + 1) (lastToFront k) (X.σ k 1 (k + 1) rfl (X.σ n m k h x v) s) =
      X.σ (n + 1) m (k + 1) (by omega) (X.act (n + 1) (lastToFront n) (X.σ n 1 (n + 1) rfl x s))
        v := by
  induction v using OnePoint.rec with
  | infty => rw [X.σ_infty, X.σ_infty, X.σ_base, X.act_base]
  | coe a =>
    induction s using OnePoint.rec with
    | infty => rw [X.σ_infty, X.σ_infty, X.act_base, X.act_base, X.σ_base]
    | coe b =>
      rw [σ_act, σ_join X h rfl rfl, σ_join X rfl (by omega) (Nat.add_comm 1 m),
        ← exchange_zero_join rfl (Nat.add_comm 1 m), σ_mulVec, ← X.act_mul]
      refine congrArg (X.act _ · _) (orthogonal_ext fun w => ?_)
      obtain ⟨u, c, rfl⟩ := exists_join rfl w
      obtain ⟨u, d, rfl⟩ := exists_join h u
      rw [exchange_zero_join rfl (Nat.add_comm 1 k), mul_mulVec, join_join h rfl rfl (by omega),
        blockSum_join, exchange_zero_join rfl (Nat.add_comm 1 m), OneMemClass.coe_one,
        Matrix.one_mulVec, ← join_join (Nat.add_comm 1 n) (by omega) h (Nat.add_comm 1 k),
        ← join_join rfl (by omega) (Nat.add_comm 1 m) (by omega), extend, blockSum_join,
        exchange_zero_join rfl (Nat.add_comm 1 n), OneMemClass.coe_one, Matrix.one_mulVec]

variable (X) in
/-- The map `X → RX`, adjoint to the structure map. -/
def toLoopSpectrum : X ⟶ loopSpectrum X where
  f n x := ⟨⟨fun s => X.act (n + 1) (lastToFront n) (X.σ n 1 (n + 1) rfl x s),
      (X.continuous_act _).comp (continuous_const.prodMk ((X.continuous_σ n 1 _ rfl).comp
        (continuous_const.prodMk continuous_id)))⟩,
    (congrArg _ (X.σ_infty _ _ _ _ _)).trans (X.act_base _ _)⟩
  continuous_f n := continuous_loopLevel ((X.continuous_act _).comp
    (continuous_const.prodMk (X.continuous_σ n 1 _ rfl)))
  f_base n := Subtype.ext (ContinuousMap.ext fun s =>
    (congrArg _ (X.σ_base _ _ _ _ _)).trans (X.act_base _ _))
  f_act n A x := Subtype.ext (ContinuousMap.ext fun s => by
    change X.act _ _ (X.σ _ _ _ _ _ _) = X.act _ _ (X.act _ _ _)
    rw [σ_act, ← X.act_mul, ← X.act_mul, extend, exchange_zero_mul_blockSum _ (Nat.add_comm 1 n)])
  f_σ n m k h x v := Subtype.ext (ContinuousMap.ext fun s => σ_σ_comm X h x v s)

/-- The natural map `X → RX`. -/
def toShiftedLoop : 𝟭 OrthogonalSpectrum.{0} ⟶ shiftedLoop where
  app := toLoopSpectrum
  naturality X Y f := OrthogonalGSpectrum.hom_ext_of_f_eq (funext fun n => funext fun x =>
    Subtype.ext (ContinuousMap.ext fun s => by
      change Y.act _ _ (Y.σ _ _ _ _ _ _) = f.f _ (X.act _ _ (X.σ _ _ _ _ _ _))
      rw [f.f_act, f.f_σ]
      rfl))

end OrthogonalSpectrum
