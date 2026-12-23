import Canon.Lemmas.MainEquivalence.Frame.CharacteristicPrimes
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Basic

/-!
# Direct images of complexes along the projective line

The direct image of a complex along the projective line can be computed from those of its
restrictions to the two charts and to their intersection. Its cohomology in one degree has the same
characteristic variety as the direct image in degree zero of the cohomology of the complex in this
degree, wherever the outer direct images of the cohomology in the neighbouring degrees vanish.

## Main definitions

* `LineSheaf.FormMap.kerMap`, `LineSheaf.FormMap.cokerMap`: restrictions of horizontal sections, and
  of forms modulo exact ones.
* `LineSheaf.FormMap.ChartImages`: the cohomology of the direct images from the charts.

## Main results

* `LineSheaf.FormMap.characteristicPrimes_homology_eq`: the direct image in degree zero.
* `LineSheaf.FormMap.ChartImages.mem_characteristicPrimes_iff`: the direct image of a complex.
-/

noncomputable section

open MvPolynomial DifferentialFrame LinearMap

/-- A module between two maps, as an extension of the kernel of the second one by the cokernel of
the first one. -/
theorem LinearMap.exists_quotient_ker {S A B C E Q : Type*} [Ring S] [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C] [AddCommGroup E] [Module S E]
    [AddCommGroup Q] [Module S Q] {a : A →ₗ[S] B} {b : B →ₗ[S] Q} {c : Q →ₗ[S] C} {e : C →ₗ[S] E}
    (hab : Function.Exact a b) (hbc : Function.Exact b c) (hce : Function.Exact c e) :
    ∃ (i : B ⧸ range a →ₗ[S] Q) (p : Q →ₗ[S] ker e), (∀ x, i (Submodule.Quotient.mk x) = b x) ∧
      (∀ y, (p y : C) = c y) ∧ Function.Injective i ∧ Function.Exact i p ∧
        Function.Surjective p := by
  refine ⟨(range a).liftQ b hab.linearMap_ker_eq.ge, c.codRestrict _ fun x => (hce _).2 ⟨x, rfl⟩,
    fun _ => rfl, fun _ => rfl, ?_, fun x => ?_, fun ⟨y, hy⟩ => ?_⟩
  · rw [← ker_eq_bot, Submodule.ker_liftQ_eq_bot _ _ _ hab.linearMap_ker_eq.le]
  · refine Subtype.ext_iff.trans ((hbc x).trans ⟨?_, ?_⟩)
    · rintro ⟨y, rfl⟩
      exact ⟨Submodule.Quotient.mk y, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨y, rfl⟩
  · obtain ⟨x, rfl⟩ := (hce y).1 hy
    exact ⟨x, rfl⟩

/-- The characteristic variety of a module between two maps. -/
theorem DifferentialFrame.characteristicPrimes_eq_of_exact {R S A B C E Q : Type*} [CommRing R]
    [IsNoetherianRing R] [Ring S] {n : ℕ} (Φ : DifferentialFrame R S n) [AddCommGroup A]
    [Module S A] [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C] [AddCommGroup E]
    [Module S E] [AddCommGroup Q] [Module S Q] {a : A →ₗ[S] B} {b : B →ₗ[S] Q} {c : Q →ₗ[S] C}
    {e : C →ₗ[S] E} (hab : Function.Exact a b) (hbc : Function.Exact b c)
    (hce : Function.Exact c e) : Φ.characteristicPrimes Q =
      Φ.characteristicPrimes (B ⧸ range a) ∪ Φ.characteristicPrimes (ker e) := by
  obtain ⟨i, p, -, -, hi, hip, hp⟩ := exists_quotient_ker hab hbc hce
  exact (characteristicPrimes_subset_of_exact i p hip).antisymm
    (Set.union_subset (characteristicPrimes_subset_of_injective i hi)
      (characteristicPrimes_subset_of_surjective p hp))

namespace LineSheaf.FormMap

variable {S N₀ N₁ N : Type*} [Ring S] [AddCommGroup N₀] [Module S N₀]
  [AddCommGroup N₁] [Module S N₁] [AddCommGroup N] [Module S N] {L : LineSheaf S N₀ N₁ N}
  (f : L.FormMap)

/-- The difference of the restrictions of two horizontal sections over the charts. -/
def kerMap : ker f.op₀ × ker f.op₁ →ₗ[S] ker f.op :=
  ((L.res₀ ∘ₗ (ker f.op₀).subtype).coprod (-(L.res₁ ∘ₗ (ker f.op₁).subtype))).codRestrict _
    fun x => by
      have h0 : f.op₁ (x.2 : N₁) = 0 := x.2.2
      have h1 : L.coord (L.coord (f.op (L.res₁ x.2))) = 0 := by
        rw [← neg_eq_zero, ← f.res₁_op₁, h0, map_zero]
      have h2 : f.op (L.res₀ x.1) = 0 := by
        rw [← f.res₀_op₀, show f.op₀ (x.1 : N₀) = 0 from x.1.2, map_zero]
      rw [LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff] at h1
      simp [h1, h2]

theorem coe_kerMap (x : ker f.op₀ × ker f.op₁) :
    (f.kerMap x : N) = L.res₀ x.1 - L.res₁ x.2 :=
  (sub_eq_add_neg _ _).symm

/-- The difference of the restrictions of two forms over the charts, modulo exact forms. -/
def cokerMap : (N₀ ⧸ range f.op₀) × (N₁ ⧸ range f.op₁) →ₗ[S] N ⧸ range f.op :=
  ((range f.op₀).mapQ (range f.op) L.res₀ (by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (f.res₀_op₀ x).symm⟩)).coprod
  ((range f.op₁).mapQ (range f.op) (L.coord.symm.toLinearMap ∘ₗ L.coord.symm.toLinearMap ∘ₗ L.res₁)
    (by
      rintro _ ⟨x, rfl⟩
      exact ⟨-L.res₁ x, by simp [f.res₁_op₁]⟩))

theorem cokerMap_mk (x : N₀) (y : N₁) :
    f.cokerMap (Submodule.Quotient.mk x, Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (L.res₀ x + L.coord.symm (L.coord.symm (L.res₁ y))) := by
  simp [cokerMap]

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {n : ℕ} (Φ : DifferentialFrame R S n)

/-- The cohomology in degree zero is an extension of compatible classes of forms by horizontal
sections over the intersection. -/
theorem characteristicPrimes_homology_eq : Φ.characteristicPrimes (f.d.Homology f.e) =
    Φ.characteristicPrimes (ker f.op ⧸ range f.kerMap) ∪
      Φ.characteristicPrimes (ker f.cokerMap) := by
  let i : ker f.op →ₗ[S] f.d.Homology f.e := Submodule.mkQ _ ∘ₗ
    (inr S N₀ (N₁ × N) ∘ₗ inr S N₁ N ∘ₗ (ker f.op).subtype).codRestrict (ker f.e)
      fun x => by simp [show f.op (x : N) = 0 from x.2]
  let p : f.d.Homology f.e →ₗ[S] (N₀ ⧸ range f.op₀) × (N₁ ⧸ range f.op₁) := Submodule.liftQ _
    (((range f.op₀).mkQ.prodMap ((range f.op₁).mkQ ∘ₗ fst S N₁ N)) ∘ₗ (ker f.e).subtype) (by
      rintro x ⟨y, hy⟩
      exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 ⟨y.1, congrArg Prod.fst hy⟩)
        ((Submodule.Quotient.mk_eq_zero _).2 ⟨y.2, congrArg (fun z : N₀ × N₁ × N => z.2.1) hy⟩))
  refine characteristicPrimes_eq_of_exact Φ (b := i) (c := p) (fun x => ?_) (fun x => ?_)
    fun ⟨x, y⟩ => ?_
  · refine (Submodule.Quotient.mk_eq_zero _).trans ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      change (f.op₀ y.1, f.op₁ y.2, L.res₀ y.1 - L.res₁ y.2) = (0, 0, (x : N)) at hy
      exact ⟨(⟨y.1, congrArg Prod.fst hy⟩, ⟨y.2, congrArg (fun z : N₀ × N₁ × N => z.2.1) hy⟩),
        Subtype.ext ((f.coe_kerMap _).trans (congrArg (fun z : N₀ × N₁ × N => z.2.2) hy))⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(y.1, y.2), Prod.ext y.1.2 (Prod.ext y.2.2 (f.coe_kerMap y).symm)⟩
  · constructor
    · obtain ⟨⟨⟨x, y, z⟩, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      intro h
      obtain ⟨a, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst h)
      obtain ⟨b, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd h)
      have h1 : f.op (z - (L.res₀ a - L.res₁ b)) = 0 := by
        rw [mem_ker, e_apply, f.res₀_op₀, f.res₁_op₁, map_neg, map_neg, L.coord.symm_apply_apply,
          L.coord.symm_apply_apply] at hx
        rw [map_sub, map_sub, ← neg_eq_zero, ← hx]
        abel
      refine ⟨⟨_, h1⟩, (Submodule.Quotient.eq _).2 ⟨-(a, b), ?_⟩⟩
      change f.d (-(a, b)) = ((0 : N₀) - f.op₀ a, (0 : N₁) - f.op₁ b, z - (L.res₀ a - L.res₁ b) - z)
      rw [map_neg, d_apply]
      ext <;> simp
    · rintro ⟨y, rfl⟩
      exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).2 (zero_mem _))
        ((Submodule.Quotient.mk_eq_zero _).2 (zero_mem _))
  · constructor
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [cokerMap_mk, Submodule.Quotient.mk_eq_zero]
      rintro ⟨z, hz⟩
      exact ⟨Submodule.Quotient.mk ⟨(x, y, z), by
        rw [mem_ker, e_apply, hz, ← add_sub_assoc, sub_self]⟩, rfl⟩
    · rintro ⟨w, hw⟩
      obtain ⟨⟨w, h⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [mem_ker, e_apply, ← add_sub_assoc, sub_eq_zero] at h
      rw [← hw]
      exact (f.cokerMap_mk _ _).trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨w.2.2, h.symm⟩)

end LineSheaf.FormMap

/-- The cohomology in one degree of the direct images of a complex from the two charts and from
their intersection to the base: the cokernel of the derivation on the cohomology of the complex in
one degree, and its kernel on the cohomology in the next degree. -/
structure LineSheaf.FormMap.ChartImages {S N₀ N₁ N M₀ M₁ M : Type*} [Ring S]
    [AddCommGroup N₀] [Module S N₀] [AddCommGroup N₁] [Module S N₁] [AddCommGroup N] [Module S N]
    [AddCommGroup M₀] [Module S M₀] [AddCommGroup M₁] [Module S M₁] [AddCommGroup M]
    [Module S M] {K : LineSheaf S N₀ N₁ N} {L : LineSheaf S M₀ M₁ M} (g : K.FormMap)
    (f : L.FormMap) (Q₀ Q₁ Q : Type*) [AddCommGroup Q₀] [Module S Q₀] [AddCommGroup Q₁]
    [Module S Q₁] [AddCommGroup Q] [Module S Q] where
  /-- Forms over the chart with coordinate `t`. -/
  i₀ : N₀ →ₗ[S] Q₀
  /-- Forms over the chart with coordinate `1 / t`. -/
  i₁ : N₁ →ₗ[S] Q₁
  /-- Forms over the intersection. -/
  i : N →ₗ[S] Q
  /-- Horizontal sections over the chart with coordinate `t`. -/
  p₀ : Q₀ →ₗ[S] M₀
  /-- Horizontal sections over the chart with coordinate `1 / t`. -/
  p₁ : Q₁ →ₗ[S] M₁
  /-- Horizontal sections over the intersection. -/
  p : Q →ₗ[S] M
  /-- Restriction from the chart with coordinate `t`. -/
  r₀ : Q₀ →ₗ[S] Q
  /-- Restriction from the chart with coordinate `1 / t`. -/
  r₁ : Q₁ →ₗ[S] Q
  exact_op_i₀ : Function.Exact g.op₀ i₀
  exact_op_i₁ : Function.Exact g.op₁ i₁
  exact_op_i : Function.Exact g.op i
  exact_i_p₀ : Function.Exact i₀ p₀
  exact_i_p₁ : Function.Exact i₁ p₁
  exact_i_p : Function.Exact i p
  exact_p_op₀ : Function.Exact p₀ f.op₀
  exact_p_op₁ : Function.Exact p₁ f.op₁
  exact_p_op : Function.Exact p f.op
  r_i₀ : ∀ x, r₀ (i₀ x) = i (K.res₀ x)
  r_i₁ : ∀ x, r₁ (i₁ x) = -i (K.coord.symm (K.coord.symm (K.res₁ x)))
  p_r₀ : ∀ x, p (r₀ x) = L.res₀ (p₀ x)
  p_r₁ : ∀ x, p (r₁ x) = L.res₁ (p₁ x)

namespace LineSheaf.FormMap

variable {R S N₀ N₁ N : Type*} [CommRing R] [Ring S] [AddCommGroup N₀] [Module S N₀]
  [AddCommGroup N₁] [Module S N₁] [AddCommGroup N] [Module S N] {K : LineSheaf S N₀ N₁ N}
  (g : K.FormMap) {n : ℕ} (Φ : DifferentialFrame R S n)

theorem characteristicPrimes_ker_kerMap_subset [IsNoetherianRing R] :
    Φ.characteristicPrimes (ker g.kerMap) ⊆ Φ.characteristicPrimes (ker g.d) := by
  let i : ker g.kerMap →ₗ[S] ker g.d :=
    ((((ker g.op₀).subtype.prodMap (ker g.op₁).subtype)) ∘ₗ (ker g.kerMap).subtype).codRestrict _
      fun x => Prod.ext x.1.1.2 (Prod.ext x.1.2.2
        ((g.coe_kerMap _).symm.trans (congrArg Subtype.val (mem_ker.1 x.2))))
  refine characteristicPrimes_subset_of_injective i fun x y h => ?_
  have h1 := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h1))
    (Subtype.ext (congrArg Prod.snd h1)))

theorem characteristicPrimes_coker_cokerMap_subset :
    Φ.characteristicPrimes ((N ⧸ range g.op) ⧸ range g.cokerMap) ⊆
      Φ.characteristicPrimes (N ⧸ range g.e) := by
  refine characteristicPrimes_subset_of_surjective ((range g.e).liftQ
    ((range g.cokerMap).mkQ ∘ₗ (range g.op).mkQ) ?_) fun y => ?_
  · rintro _ ⟨⟨x, y, z⟩, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero _).2
      ⟨(Submodule.Quotient.mk x, Submodule.Quotient.mk y), ?_⟩
    rw [cokerMap_mk]
    refine (Submodule.Quotient.eq _).2 ⟨z, ?_⟩
    rw [e_apply]
    abel
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk y, rfl⟩

namespace ChartImages

variable {M₀ M₁ M Q₀ Q₁ Q : Type*} [AddCommGroup M₀] [Module S M₀] [AddCommGroup M₁]
  [Module S M₁] [AddCommGroup M] [Module S M] {L : LineSheaf S M₀ M₁ M} {f : L.FormMap}
  [AddCommGroup Q₀] [Module S Q₀] [AddCommGroup Q₁] [Module S Q₁] [AddCommGroup Q] [Module S Q]
  {g} (c : g.ChartImages f Q₀ Q₁ Q)

/-- The difference of the restrictions from the two charts. -/
abbrev diff : Q₀ × Q₁ →ₗ[S] Q :=
  c.r₀ ∘ₗ fst S Q₀ Q₁ - c.r₁ ∘ₗ snd S Q₀ Q₁

/-- The forms modulo exact ones, and the horizontal sections. -/
theorem exists_quotients : ∃ (i₀ : N₀ ⧸ range g.op₀ →ₗ[S] Q₀) (i₁ : N₁ ⧸ range g.op₁ →ₗ[S] Q₁)
    (i : N ⧸ range g.op →ₗ[S] Q) (p₀ : Q₀ →ₗ[S] ker f.op₀) (p₁ : Q₁ →ₗ[S] ker f.op₁)
    (p : Q →ₗ[S] ker f.op),
      (Function.Injective i₀ ∧ Function.Exact i₀ p₀ ∧ Function.Surjective p₀) ∧
        (Function.Injective i₁ ∧ Function.Exact i₁ p₁ ∧ Function.Surjective p₁) ∧
          (Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p) ∧
            (∀ x, c.diff (i₀ x.1, i₁ x.2) = i (g.cokerMap x)) ∧
              ∀ y, p (c.diff y) = f.kerMap (p₀ y.1, p₁ y.2) := by
  obtain ⟨i₀, p₀, hi₀, hp₀, h₀⟩ := exists_quotient_ker c.exact_op_i₀ c.exact_i_p₀ c.exact_p_op₀
  obtain ⟨i₁, p₁, hi₁, hp₁, h₁⟩ := exists_quotient_ker c.exact_op_i₁ c.exact_i_p₁ c.exact_p_op₁
  obtain ⟨i, p, hi, hp, h⟩ := exists_quotient_ker c.exact_op_i c.exact_i_p c.exact_p_op
  refine ⟨i₀, i₁, i, p₀, p₁, p, h₀, h₁, h, fun ⟨x, y⟩ => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [cokerMap_mk, hi, map_add, ← c.r_i₀, ← neg_neg (c.i (K.coord.symm _)), ← c.r_i₁,
      ← sub_eq_add_neg, ← hi₀, ← hi₁]
    rfl
  · refine Subtype.ext ((hp _).trans (Eq.trans ?_ (f.coe_kerMap _).symm))
    rw [hp₀, hp₁, ← c.p_r₀, ← c.p_r₁, ← map_sub]
    rfl

theorem mem_characteristicPrimes_ker_diff [IsNoetherianRing R]
    {θ : PrimeSpectrum (MvPolynomial (Fin n) R)} (h : θ ∉ Φ.characteristicPrimes (ker f.kerMap)) :
    θ ∈ Φ.characteristicPrimes (ker c.diff) ↔ θ ∈ Φ.characteristicPrimes (ker g.cokerMap) := by
  obtain ⟨i₀, i₁, i, p₀, p₁, p, ⟨inj₀, exact₀, -⟩, ⟨inj₁, exact₁, -⟩, ⟨inj, -⟩, hi, hp⟩ :=
    c.exists_quotients
  let j : ker g.cokerMap →ₗ[S] ker c.diff :=
    ((i₀.prodMap i₁) ∘ₗ (ker g.cokerMap).subtype).codRestrict _ fun x => by
      refine (hi x.1).trans ?_
      rw [show g.cokerMap x.1 = 0 from x.2, map_zero]
  let q : ker c.diff →ₗ[S] ker f.kerMap :=
    ((p₀.prodMap p₁) ∘ₗ (ker c.diff).subtype).codRestrict _ fun x => by
      refine (hp x.1).symm.trans ?_
      rw [show c.diff x.1 = 0 from x.2, map_zero]
  have hj : Function.Injective j := fun x y hxy => by
    have h1 := congrArg Subtype.val hxy
    exact Subtype.ext (Prod.ext (inj₀ (congrArg Prod.fst h1)) (inj₁ (congrArg Prod.snd h1)))
  have hjq : Function.Exact j q := fun x => by
    constructor
    · intro hx
      have h1 := congrArg Subtype.val hx
      obtain ⟨a, ha⟩ := (exact₀ x.1.1).1 (congrArg Prod.fst h1)
      obtain ⟨b, hb⟩ := (exact₁ x.1.2).1 (congrArg Prod.snd h1)
      refine ⟨⟨(a, b), inj ?_⟩, Subtype.ext (Prod.ext ha hb)⟩
      rw [← hi (a, b), ha, hb, map_zero]
      exact x.2
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (Prod.ext ((exact₀ _).2 ⟨_, rfl⟩) ((exact₁ _).2 ⟨_, rfl⟩))
  exact ⟨fun hθ => (characteristicPrimes_subset_of_exact j q hjq hθ).resolve_right h,
    fun hθ => characteristicPrimes_subset_of_injective j hj hθ⟩

theorem mem_characteristicPrimes_coker_diff [IsNoetherianRing R]
    {θ : PrimeSpectrum (MvPolynomial (Fin n) R)}
    (h : θ ∉ Φ.characteristicPrimes ((N ⧸ range g.op) ⧸ range g.cokerMap)) :
    θ ∈ Φ.characteristicPrimes (Q ⧸ range c.diff) ↔
      θ ∈ Φ.characteristicPrimes (ker f.op ⧸ range f.kerMap) := by
  obtain ⟨i₀, i₁, i, p₀, p₁, p, ⟨-, -, surj₀⟩, ⟨-, -, surj₁⟩, ⟨-, exact, surj⟩, hi, hp⟩ :=
    c.exists_quotients
  let j : (N ⧸ range g.op) ⧸ range g.cokerMap →ₗ[S] Q ⧸ range c.diff :=
    (range g.cokerMap).mapQ _ i (by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, hi x⟩)
  let q : Q ⧸ range c.diff →ₗ[S] ker f.op ⧸ range f.kerMap :=
    (range c.diff).mapQ _ p (by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, (hp x).symm⟩)
  have hq : Function.Surjective q := fun y => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, rfl⟩ := surj y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hjq : Function.Exact j q := fun x => by
    constructor
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      intro hx
      obtain ⟨⟨a, b⟩, hab⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
      obtain ⟨a, rfl⟩ := surj₀ a
      obtain ⟨b, rfl⟩ := surj₁ b
      obtain ⟨y, hy⟩ := (exact (x - c.diff (a, b))).1 (by rw [map_sub, hp, hab, sub_self])
      refine ⟨Submodule.Quotient.mk y, (Submodule.Quotient.eq _).2 ⟨-(a, b), ?_⟩⟩
      rw [hy, map_neg]
      abel
    · rintro ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact (Submodule.Quotient.mk_eq_zero _).2 ((exact _).2 ⟨y, rfl⟩ ▸ zero_mem _)
  exact ⟨fun hθ => (characteristicPrimes_subset_of_exact j q hjq hθ).resolve_left h,
    fun hθ => characteristicPrimes_subset_of_surjective q hq hθ⟩

/-- **The direct image of a complex in one degree** has the same characteristic variety at `θ` as
the direct image in degree zero of the cohomology `g` of the complex in this degree, if the outer
direct images of the cohomology `h`, `f` in the neighbouring degrees do not count there. -/
theorem mem_characteristicPrimes_iff [IsNoetherianRing R] {P₀ P₁ P A₀ A₁ A E : Type*}
    [AddCommGroup P₀] [Module S P₀] [AddCommGroup P₁] [Module S P₁] [AddCommGroup P] [Module S P]
    [AddCommGroup A₀] [Module S A₀] [AddCommGroup A₁] [Module S A₁] [AddCommGroup A] [Module S A]
    [AddCommGroup E] [Module S E] {H : LineSheaf S P₀ P₁ P} {h : H.FormMap}
    (a : h.ChartImages g A₀ A₁ A) {δ : A →ₗ[S] E} {σ : E →ₗ[S] Q₀ × Q₁}
    (h₁ : Function.Exact a.diff δ) (h₂ : Function.Exact δ σ) (h₃ : Function.Exact σ c.diff)
    {θ : PrimeSpectrum (MvPolynomial (Fin n) R)}
    (hh : θ ∉ Φ.characteristicPrimes (P ⧸ range h.e))
    (hf : θ ∉ Φ.characteristicPrimes (ker f.d)) :
    θ ∈ Φ.characteristicPrimes E ↔ θ ∈ Φ.characteristicPrimes (g.d.Homology g.e) := by
  rw [characteristicPrimes_eq_of_exact Φ h₁ h₂ h₃, characteristicPrimes_homology_eq,
    Set.mem_union, Set.mem_union, a.mem_characteristicPrimes_coker_diff Φ fun h =>
      hh (characteristicPrimes_coker_cokerMap_subset _ Φ h),
    c.mem_characteristicPrimes_ker_diff Φ fun h =>
      hf (characteristicPrimes_ker_kerMap_subset _ Φ h)]

end ChartImages

end LineSheaf.FormMap
