import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.ChartDerivationSystems
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ChartConnection

/-!
# Transport along polynomial paths

Let a torsor with connection along a curve have the derivation `δ` over a chart.  A polynomial path
of points of the torsor over the chart that moves with `δ`, up to a nilpotent factor, is the
transport of its beginning along the path of its points of the chart.

## Main results

* `SatakeTheory.CoarseFunctor.Krichever.eq_zero_of_derivative_eq`: uniqueness of such paths.
* `SatakeTheory.CoarseFunctor.Krichever.transport_path`: the end of a path is the transport of its
  beginning.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Polynomial
open DeRhamCrystal TrivSqZeroExt
open AlgebraicGeometry.SchemeTorsor (AffineRestriction ConnectionAlongFst)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstFst)
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor.Krichever

section Polynomial

variable {T : Type*} [CommRing T] [Algebra ℚ T] {s : T}

/-- A polynomial whose derivative is divisible by a constant is constant modulo it. -/
theorem C_dvd_sub_C_of_dvd_derivative {q : T[X]} (h : C s ∣ derivative q) :
    C s ∣ q - C (q.coeff 0) := by
  refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
  rcases i with _ | i
  · simp
  · have hi : IsUnit ((i : T) + 1) := by
      simpa using (IsUnit.mk0 ((i + 1 : ℕ) : ℚ) (Nat.cast_ne_zero.2 i.succ_ne_zero)).map
        (algebraMap ℚ T)
    have := (C_dvd_iff_dvd_coeff _ _).1 h i
    rw [coeff_derivative, hi.dvd_mul_right] at this
    simpa [coeff_C] using this

/-- **Paths that move with a map of the indices** up to a nilpotent factor are determined by their
beginnings. -/
theorem eq_zero_of_derivative_eq {ι : Type*} {δ : ι → ι} {p : ι → T[X]} (hs : IsNilpotent s)
    {c : T[X]} (hp : ∀ a, derivative (p a) = C s * c * p (δ a)) (h0 : ∀ a, (p a).coeff 0 = 0)
    (a : ι) : p a = 0 := by
  have key (n : ℕ) : ∀ a, C (s ^ n) ∣ p a := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro a
      have h : C (s ^ (n + 1)) ∣ derivative (p a) := by
        rw [hp, pow_succ', C_mul, mul_assoc]
        exact mul_dvd_mul_left _ ((ih _).mul_left _)
      simpa [h0] using C_dvd_sub_C_of_dvd_derivative h
  obtain ⟨n, hn⟩ := hs
  simpa [hn] using key n a

end Polynomial

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {R : CommAlgCat.{u} k} {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R)}
  {A : Type u} [CommRing A] [Algebra k A] {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X}
  {τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b}
  {r : AffineRestriction P (prodChart j R)} {C' : P.ConnectionAlongFst}

omit [CharZero k] [HopfAlgebra k H] [IsSeparated X.hom] in
/-- Points of a chart with parameters that differ by nilpotents and have the same parameters are
close. -/
theorem isParameterClose_prodChart {T : Type u} [CommRing T] [Algebra k T]
    {f g : R ⊗[k] A →ₐ[k] T} (h : IsNilClose f g) (hR : ∀ s : R, f (s ⊗ₜ 1) = g (s ⊗ₜ 1)) :
    IsParameterClose T (algHomEquivSpec f ≫ prodChart j R) (algHomEquivSpec g ≫ prodChart j R) := by
  refine ⟨?_, ?_⟩
  · simp only [Category.assoc, prodChart_fst, ← algHomEquivSpec_comp_assoc]
    exact (isClose_algHomEquivSpec_iff.2 fun a => h (1 ⊗ₜ a)).comp_right j
  · simp only [Category.assoc, prodChart_snd, ← algHomEquivSpec_comp]
    exact congrArg _ (AlgHom.ext hR)

omit [CharZero k] [IsSeparated X.hom] in
/-- Transports compose. -/
theorem map_eq_of_map_eq {T : Type u} [CommRing T] [Algebra k T]
    {w w₁ w₂ w₃ : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot}
    {b₁ b₂ b₃ : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R} {h₁ h₂}
    (e₁ : τ.map w b₁ h₁ = w₁) (e₂ : τ.map w₁ b₂ h₂ = w₂) (e₃ : ∀ h, τ.map w₂ b₃ h = w₃)
    (h : IsParameterClose T (w ≫ P.proj) b₃) : τ.map w b₃ h = w₃ := by
  subst e₁ e₂
  have h₂' := h₂
  rw [τ.map_proj] at h₂'
  rw [← e₃ (by rw [τ.map_proj]; exact (h₁.trans h₂').symm.trans h),
    τ.map_map _ _ _ _ _ (by rw [τ.map_proj]; exact h₁.symm.trans h), τ.map_map _ _ _ _ _ h]

/-- **The end of a path that moves with the connection** is the transport of its beginning. -/
theorem transport_path (hτ : τ.ExtendsConnection C') {d : Derivation k (R ⊗[k] A) (R ⊗[k] A)}
    {δ : Derivation k r.torsor.A r.torsor.A} (hC : C'.HasDerivation r δ)
    (hdR : ∀ s : R, d (s ⊗ₜ 1) = 0)
    (hδd : ∀ b, δ (algebraMap (R ⊗[k] A) r.torsor.A b) = algebraMap _ r.torsor.A (d b))
    {T : Type u} [CommRing T] [Algebra k T] {s : T} (hs : IsNilpotent s) {c : T[X]}
    {p : r.torsor.A →ₐ[k] T[X]} (hp : ∀ a, derivative (p a) = C s * c * p (δ a))
    {F₀ F₁ : r.torsor.A →ₐ[k] T} (h₀ : ∀ a, F₀ a = (p a).coeff 0) (h₁ : ∀ a, F₁ a = (p a).eval 1)
    {b₁ : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
    (hb₁ : (algHomEquivSpec F₁ ≫ r.point) ≫ P.proj = b₁) (h) :
    τ.map (algHomEquivSpec F₀ ≫ r.point) b₁ h = algHomEquivSpec F₁ ≫ r.point := by
  subst hb₁
  let _ : Algebra ℚ T := ((algebraMap k T).comp (algebraMap ℚ k)).toAlgebra
  let B : R ⊗[k] A →ₐ[k] r.torsor.A := IsScalarTower.toAlgHom k _ _
  let K : T →ₐ[k] T[X] := (CAlgHom : T →ₐ[T] T[X]).restrictScalars k
  let b : R ⊗[k] A →ₐ[k] T[X] := p.comp B
  let p₀ : r.torsor.A →ₐ[k] T[X] := K.comp F₀
  have hp₀ (a) : p₀ a = C ((p a).coeff 0) := congrArg C (h₀ a)
  have hb (x) : derivative (b x) = C s * c * b (d x) :=
    (hp _).trans (congrArg (fun y => C s * c * p y) (hδd x))
  have hclose : IsParameterClose T[X] ((algHomEquivSpec p₀ ≫ r.point) ≫ P.proj)
      (algHomEquivSpec b ≫ prodChart j R) := by
    rw [ConnectionAlongFst.algHomEquivSpec_point_proj]
    refine isParameterClose_prodChart (fun x => ?_) fun x => ?_
    · obtain ⟨q, hq⟩ := C_dvd_sub_C_of_dvd_derivative (s := s) (q := b x)
        (by rw [hb, mul_assoc]; exact dvd_mul_right _ _)
      change IsNilpotent (b x - p₀ (B x))
      rw [hp₀]
      exact hq ▸ (Commute.all _ _).isNilpotent_mul_right (hs.map C)
    · have := C_dvd_sub_C_of_dvd_derivative (s := 0) (q := b (x ⊗ₜ 1)) (by rw [hb, hdR]; simp)
      rw [C_0, zero_dvd_iff, sub_eq_zero] at this
      exact (hp₀ _).trans this.symm
  obtain ⟨G, hG, hGb⟩ := r.exists_algHom (τ.map (algHomEquivSpec p₀ ≫ r.point)
    (algHomEquivSpec b ≫ prodChart j R) hclose) b (τ.map_proj _ _ _)
  have hcl {T' : Type u} [CommRing T'] [Algebra k T'] (φ : T[X] →ₐ[k] T') :
      IsParameterClose T' ((algHomEquivSpec (φ.comp p₀) ≫ r.point) ≫ P.proj)
        (algHomEquivSpec (φ.comp b) ≫ prodChart j R) := by
    simpa [algHomEquivSpec_comp] using hclose.comp φ
  have hnat {T' : Type u} [CommRing T'] [Algebra k T'] (φ : T[X] →ₐ[k] T') :
      τ.map _ _ (hcl φ) = algHomEquivSpec (φ.comp G) ≫ r.point := by
    rw [algHomEquivSpec_comp_assoc φ G, hG, τ.comp_map φ _ _ hclose]
    · exact τ.map_congr (algHomEquivSpec_comp_assoc _ _ _) (algHomEquivSpec_comp_assoc _ _ _)
    · simpa using hclose.comp φ
  -- the transport moves with the connection
  have hG' (a) : derivative (G a) = C s * c * G (δ a) := by
    obtain ⟨σ, hσ⟩ := (derivative'.restrictScalars k :
      Derivation k T[X] T[X]).exists_algHom_dualNumber
    let i := inlAlgHom k T[X] T[X]
    have he : (inr (C s * c) : DualNumber T[X]) * inr (C s * c) = 0 := inr_mul_inr _ _ _
    obtain ⟨G', hG'⟩ := exists_algHom_add δ (i.comp G) he
    obtain ⟨c', hp', hc', hpa⟩ := hC.exists_pointAlong hdR hδd he hG'
    have h₃ : IsParameterClose _ ((algHomEquivSpec (i.comp G) ≫ r.point) ≫ P.proj)
        (c' ≫ firstFst X ▷ parameters R) := by
      rw [hp']
      exact .of_firstOver c'
    have hGB (x) : G (B x) = b x := DFunLike.congr_fun hGb x
    have hbase : G'.comp B = σ.comp b := AlgHom.ext fun x => by
      have hδB : δ (B x) = B (d x) := hδd x
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hG', hσ]
      ext <;> simp [i, hGB, hδB, hb, inlAlgHom]
    have key : σ.comp G = G' := by
      refine r.algHom_ext ?_ (AlgHom.ext fun x =>
        (congrArg σ (hGB x)).trans (DFunLike.congr_fun hbase x).symm)
      have hσp : σ.comp p₀ = i.comp p₀ := AlgHom.ext fun y => by
        change σ (p₀ y) = i (p₀ y)
        rw [hp₀, hσ]
        ext <;> simp [i, inlAlgHom]
      have e₁ : algHomEquivSpec (σ.comp b) ≫ prodChart j R = c' ≫ firstFst X ▷ parameters R := by
        rw [hc', ConnectionAlongFst.algHomEquivSpec_point_proj]
        exact congrArg (algHomEquivSpec · ≫ _) hbase.symm
      rw [← hnat σ, ← (hτ c' _ hp' h₃).trans hpa]
      have e₂ := hnat i
      refine (τ.map_congr (congrArg (algHomEquivSpec · ≫ _) hσp) e₁).trans
        ((τ.map_map _ _ _ (hcl i) ?_ ?_).symm.trans (τ.map_congr e₂ rfl))
      · rw [e₂]
        exact h₃
      · exact e₁ ▸ hσp ▸ hcl σ
    have := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun key a)
    rw [hG', AlgHom.comp_apply, hσ] at this
    simpa [i, inlAlgHom] using this
  let ev (t : T) : T[X] →ₐ[k] T := (aeval (R := T) t).restrictScalars k
  have hev (t : T) (q : T[X]) : ev t q = q.eval t := by simp [ev, aeval_def]
  have hevp (t : T) : (ev t).comp p₀ = F₀ := AlgHom.ext fun a => by
    rw [AlgHom.comp_apply, hp₀, hev, eval_C, h₀]
  have hproj {F : r.torsor.A →ₐ[k] T} {t : T} (hF : ∀ a, F a = ev t (p a)) :
      algHomEquivSpec ((ev t).comp b) ≫ prodChart j R = (algHomEquivSpec F ≫ r.point) ≫ P.proj := by
    rw [ConnectionAlongFst.algHomEquivSpec_point_proj]
    exact congrArg (algHomEquivSpec · ≫ _) (AlgHom.ext fun x => (hF _).symm)
  have hF₀ (a) : F₀ a = ev 0 (p a) := by rw [h₀, hev, coeff_zero_eq_eval_zero]
  have h0 : (ev 0).comp G = F₀ := by
    refine r.algHom_ext ?_ (AlgHom.ext fun x => ?_)
    · rw [← hnat (ev 0)]
      exact (τ.map_congr (congrArg (algHomEquivSpec · ≫ _) (hevp 0)) (hproj hF₀)
        (h' := .refl _)).trans (τ.map_self _ _)
    · exact (congrArg (ev 0) (DFunLike.congr_fun hGb x)).trans (hF₀ _).symm
  have hpG (a) : p a = G a := sub_eq_zero.1 <| eq_zero_of_derivative_eq (p := fun a => p a - G a)
    (δ := δ) hs (fun a => by rw [map_sub, hp, hG', mul_sub]) (fun a => by
      rw [coeff_sub, ← h₀, ← h0, AlgHom.comp_apply, hev, coeff_zero_eq_eval_zero, sub_self]) a
  have hF₁ (a) : F₁ a = ev 1 (p a) := by rw [h₁, hev]
  refine (τ.map_congr (congrArg (algHomEquivSpec · ≫ _) (hevp 1).symm) (hproj hF₁).symm).trans
    ((hnat (ev 1)).trans (congrArg (algHomEquivSpec · ≫ _) (AlgHom.ext fun a => ?_)))
  rw [hF₁, hpG]
  rfl

end SatakeTheory.CoarseFunctor.Krichever

end
