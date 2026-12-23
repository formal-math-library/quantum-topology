import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts

/-!
# Self-products in the gerbe of square roots

Two maps of square roots over one map of points differ by a square root of one, that is, by a sign
on each of two open parts. So the coproduct of a square root with itself is that of the point
underneath, once for each sign, if the two maps to the latter agree on the line.

## Main results

* `AlgHom.existsUnique_signs`: algebra maps from functions on the signs.
* `LanglandsStatement.SquareRootPoint.exists_root_eq_smul`: maps of square roots.
* `MainEquivalence.exists_coproduct_squareRootPoint`: the coproduct.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry LanglandsStatement LanglandsSpectral

/-- Scalars that act in one way on a spanning set of an invertible module are equal. -/
theorem Module.Invertible.eq_of_smul_eq {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    [Module.Invertible S N] {s : Set N} (hs : Submodule.span S s = ⊤) {r r' : S}
    (h : ∀ x ∈ s, r • x = r' • x) : r = r' := by
  refine FaithfulSMul.eq_of_smul_eq_smul (α := N) fun x ↦ ?_
  have hx : x ∈ Submodule.span S s := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => simp [smul_add, hx, hy]
  | smul a x _ hx => rw [smul_comm r a, hx, smul_comm]

/-- Algebra maps from the functions on the signs with values in an algebra are given by a map of the
latter and a square root of one. -/
theorem AlgHom.existsUnique_signs {k C S : Type*} [CommRing k] [CommRing C] [CommRing S]
    [Algebra k C] [Algebra k S] (h2 : IsUnit (2 : k)) (φ : C →ₐ[k] S) {u : S} (hu : u * u = 1) :
    ∃! E : (ℤˣ → C) →ₐ[k] S, (∀ c, E (fun _ ↦ c) = φ c) ∧ E (fun ε ↦ ((ε : ℤ) : C)) = u := by
  obtain ⟨a, ha⟩ := h2.exists_right_inv
  have hS : algebraMap k S a * 2 = 1 := by
    rw [← map_ofNat (algebraMap k S), ← map_mul, mul_comm, ha, map_one]
  have hC : algebraMap k C a * 2 = 1 := by
    rw [← map_ofNat (algebraMap k C), ← map_mul, mul_comm, ha, map_one]
  let b := algebraMap k S a
  let E : (ℤˣ → C) →ₐ[k] S :=
    { toFun w := φ (w 1) * (b * (1 + u)) + φ (w (-1)) * (b * (1 - u))
      map_one' := by
        simp only [Pi.one_apply, map_one]
        linear_combination hS
      map_mul' w w' := by
        simp only [Pi.mul_apply, map_mul]
        linear_combination (-φ (w 1) * φ (w' 1) * b * (1 + u) -
          φ (w (-1)) * φ (w' (-1)) * b * (1 - u)) * hS -
          (φ (w 1) - φ (w (-1))) * (φ (w' 1) - φ (w' (-1))) * b * b * hu
      map_zero' := by simp
      map_add' w w' := by
        simp only [Pi.add_apply, map_add]
        ring
      commutes' r := by
        simp only [Pi.algebraMap_apply, AlgHom.commutes]
        linear_combination algebraMap k S r * hS }
  refine ⟨E, ⟨fun c ↦ ?_, ?_⟩, fun E' ⟨h, h'⟩ ↦ AlgHom.ext fun w ↦ ?_⟩
  · change φ c * (b * (1 + u)) + φ c * (b * (1 - u)) = φ c
    linear_combination φ c * hS
  · change φ (((1 : ℤˣ) : ℤ) : C) * (b * (1 + u)) + φ (((-1 : ℤˣ) : ℤ) : C) * (b * (1 - u)) = u
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, map_one, map_neg]
    linear_combination u * hS
  · have hw : w = (fun _ ↦ w 1) * ((fun _ ↦ algebraMap k C a) * (1 + fun ε : ℤˣ ↦ ((ε : ℤ) : C))) +
        (fun _ ↦ w (-1)) * ((fun _ ↦ algebraMap k C a) * (1 - fun ε : ℤˣ ↦ ((ε : ℤ) : C))) := by
      funext ε
      obtain rfl | rfl := Int.units_eq_one_or ε
      · simp
        linear_combination - w 1 * hC
      · simp
        linear_combination - w (-1) * hC
    conv_lhs => rw [hw]
    rw [map_add, map_mul, map_mul, map_mul, map_mul, map_add, map_sub, map_one, h, h, h, h',
      AlgHom.commutes]
    rfl

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Two maps of square roots over one map of points** differ by a square root of one. -/
theorem SquareRootPoint.exists_root_eq_smul {x z : SquareRootPoint L} {p q : x ⟶ z}
    (h : p.point = q.point) :
    ∃ u : X.p.obj z.point, u * u = 1 ∧ ∀ δ, q.root δ = u • p.root δ := by
  obtain ⟨g, ⟨hg, hpg⟩, -⟩ := existsUnique_semilinear_factor (τ := RingHom.id (X.p.obj z.point))
    p.root p.root_smul p.span_range_root q.root (fun r x ↦ by rw [q.root_smul, ← h]; rfl)
  obtain ⟨u, hu⟩ := (Module.Invertible.toModuleEnd_bijective _ _).2
    ({ toFun := g, map_add' := map_add g, map_smul' := hg } : Module.End (X.p.obj z.point) z.root)
  have hu' (δ) : q.root δ = u • p.root δ :=
    (hpg δ).symm.trans (DFunLike.congr_fun hu (p.root δ)).symm
  refine ⟨u, Module.Invertible.eq_of_smul_eq (L.span_range_map p.point) ?_, hu'⟩
  rintro _ ⟨l, rfl⟩
  obtain ⟨w, rfl⟩ := x.square_surjective l
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, smul_add, ha, hb, smul_add]
  | tmul a b =>
    rw [lift.tmul, one_smul]
    have h₁ := q.map_square a b
    rw [← h, hu', hu', LinearMap.map_smul₂, map_smul, smul_smul, ← p.map_square] at h₁
    exact h₁.symm

end LanglandsStatement

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Self-products in the gerbe of square roots**: the functions on the coproduct of a square root
with itself are those on the coproduct underneath, once for each sign by which the two maps of roots
differ. -/
theorem exists_coproduct_squareRootPoint (h2 : IsUnit (2 : k)) {x : SquareRootPoint L}
    {c : X.obj} {m m' : x.point ⟶ c}
    (hc : ∀ {z : X.obj} (f g : x.point ⟶ z), ∃! t : c ⟶ z, m ≫ t = f ∧ m' ≫ t = g)
    (hL : ∀ l, L.map m l = L.map m' l) :
    ∃ (d : SquareRootPoint L) (n n' : x ⟶ d) (ψ : X.p.obj d.point ≃ₐ[k] (ℤˣ → X.p.obj c)),
      (∀ {z : SquareRootPoint L} (f g : x ⟶ z), ∃! t : d ⟶ z, n ≫ t = f ∧ n' ≫ t = g) ∧
        ∀ {z : SquareRootPoint L} (t : d ⟶ z) (s : c ⟶ z.point) (ε : ℤˣ), m ≫ s = (n ≫ t).point →
          m' ≫ s = (n' ≫ t).point → (∀ δ, (n' ≫ t).root δ = ε • (n ≫ t).root δ) →
            ∀ w, (X.p.map t.point).hom (ψ.symm w) = (X.p.map s).hom (w ε) := by
  have fac {P Q T : SquareRootPoint L} (μ : P ⟶ Q) (ν : P ⟶ T)
      (g : X.p.obj Q.point ⟶ X.p.obj T.point) (h : X.p.map ν.point = X.p.map μ.point ≫ g) :
      ∃ χ : Q ⟶ T, X.p.map χ.point = g ∧ μ ≫ χ = ν := (squareRootGerbe L).exists_factor μ ν g h
  have hmm' (r) : (X.p.map m).hom r = (X.p.map m').hom r := by
    refine Module.Invertible.eq_of_smul_eq (L.span_range_map m) ?_
    rintro _ ⟨l, rfl⟩
    rw [← L.map_smul, hL, L.map_smul, hL]
  obtain ⟨N, hN, sq, hs, a, ha⟩ := exists_squareRootPoint_push x m
  obtain ⟨y, rfl, a, ha⟩ : ∃ (y : SquareRootPoint L) (h : y.point = c) (a : x ⟶ y),
      a.point ≫ eqToHom h = m := ⟨⟨c, N, hN, sq, hs⟩, rfl, a, by simp [ha]⟩
  rw [eqToHom_refl, Category.comp_id] at ha
  subst ha
  obtain ⟨a', ha', har⟩ := exists_squareRootPoint_hom m' a.root
    (fun r δ ↦ by rw [a.root_smul, hmm']) (fun δ δ' ↦ by rw [← hL, a.map_square])
  let C := X.p.obj y.point
  obtain ⟨d, j, e, hj⟩ := y.exists_lift_iso (S := .of k (ℤˣ → C))
    (CommAlgCat.ofHom (Pi.constAlgHom k ℤˣ C))
  let e' : (ℤˣ → C) ≃ₐ[k] X.p.obj d.point := CommAlgCat.algEquivOfIso e
  replace hj (r) : (X.p.map j.point).hom r = e' (fun _ ↦ r) := congrArg (fun f ↦ f.hom r) hj
  let v := e' fun ε : ℤˣ ↦ ((ε : ℤ) : C)
  have hv : v * v = 1 := by
    rw [← map_mul, ← map_one e']
    refine congrArg e' (funext fun ε ↦ ?_)
    obtain rfl | rfl := Int.units_eq_one_or ε <;> simp
  obtain ⟨σ, hσ, hσr⟩ := exists_squareRootPoint_hom (P := d) (Q := d) (𝟙 _)
    (DistribSMul.toAddMonoidHom _ v) (fun r δ ↦ by simp [smul_comm v r]) (fun δ δ' ↦ by
      simp [L.map_id, smul_smul, hv])
  let n := a ≫ j
  let n' := a' ≫ j ≫ σ
  have hn {z : SquareRootPoint L} (t : d ⟶ z) : a.point ≫ j.point ≫ t.point = (n ≫ t).point :=
    (Category.assoc _ _ _).symm
  have hn' {z : SquareRootPoint L} (t : d ⟶ z) : m' ≫ j.point ≫ t.point = (n' ≫ t).point := by
    simp [n', ha', hσ]
  have hr {z : SquareRootPoint L} (t : d ⟶ z) (δ) :
      (n' ≫ t).root δ = (X.p.map t.point).hom v • (n ≫ t).root δ := by
    simp [n', n, hσr, har, t.root_smul]
  have hu {z : SquareRootPoint L} (t : d ⟶ z) {u} (h : ∀ δ, (n' ≫ t).root δ = u • (n ≫ t).root δ) :
      (X.p.map t.point).hom v = u := by
    refine Module.Invertible.eq_of_smul_eq (n ≫ t).span_range_root ?_
    rintro _ ⟨δ, rfl⟩
    rw [← hr, h]
  have hC {z : SquareRootPoint L} (t : d ⟶ z) (r) :
      (X.p.map t.point).hom (e' fun _ ↦ r) = (X.p.map (j.point ≫ t.point)).hom r := by
    rw [← hj, X.p.map_comp]
    rfl
  refine ⟨d, n, n', e'.symm, fun {z} f g ↦ ?_, fun {z} t s ε hs hs' hε w ↦ ?_⟩
  · obtain ⟨s, ⟨hs, hs'⟩, hsu⟩ := hc f.point g.point
    obtain ⟨h, hh, haf⟩ := fac a f (X.p.map s) (by rw [← X.p.map_comp, hs])
    have hh' : h.point = s := X.hom_ext_of_factor a.point hh
      ((congrArg SquareRootPoint.Hom.point haf).trans hs.symm)
    obtain ⟨u, hu₁, hg⟩ :=
      SquareRootPoint.exists_root_eq_smul (p := a' ≫ h) (q := g) (by simp [ha', hh', hs'])
    replace hg (δ) : g.root δ = u • f.root δ := by
      rw [hg, ← haf]
      simp [har]
    obtain ⟨E, ⟨hE, hE'⟩, hEu⟩ := AlgHom.existsUnique_signs h2 (X.p.map s).hom hu₁
    obtain ⟨t, ht, hjt⟩ := fac j h (CommAlgCat.ofHom (E.comp e'.symm.toAlgHom))
      (CommAlgCat.hom_ext (AlgHom.ext fun r ↦ by
        change (X.p.map h.point).hom r = E (e'.symm ((X.p.map j.point).hom r))
        rw [hj, e'.symm_apply_apply, hE, hh]))
    have hnt : n ≫ t = f := by rw [Category.assoc, hjt, haf]
    refine ⟨t, ⟨hnt, SquareRootPoint.Hom.ext ?_ (AddMonoidHom.ext fun δ ↦ ?_)⟩,
      fun t' ⟨h₁, h₂⟩ ↦ ?_⟩
    · rw [← hn', ← hs', ← hh', ← hjt]
      rfl
    · rw [hr, hnt, hg, ht]
      exact congrArg (· • f.root δ) ((congrArg E (e'.symm_apply_apply _)).trans hE')
    · have hs₁ : j.point ≫ t'.point = s := hsu _ ⟨(hn t').trans (congrArg _ h₁),
        (hn' t').trans (congrArg _ h₂)⟩
      have hE₁ := hEu ((X.p.map t'.point).hom.comp e'.toAlgHom)
        ⟨fun r ↦ (hC t' r).trans (by rw [hs₁]), hu t' fun δ ↦ by rw [h₁, h₂, hg]⟩
      refine (squareRootGerbe L).hom_ext_of_factor j (Eq.trans ?_ ht.symm)
        ((squareRootGerbe L).hom_ext_of_factor a (congrArg X.p.map (hs₁.trans hh'.symm))
          ((Category.assoc _ _ _).symm.trans (h₁.trans haf.symm)) |>.trans hjt.symm)
      rw [← hE₁]
      exact CommAlgCat.hom_ext (AlgHom.ext fun r ↦
        (congrArg (X.p.map t'.point).hom (e'.apply_symm_apply r)).symm)
  · obtain rfl : s = j.point ≫ t.point := (hc _ _).unique ⟨hs, hs'⟩ ⟨hn t, hn' t⟩
    have hε₁ : ((ε : ℤ) : X.p.obj z.point) * ((ε : ℤ) : X.p.obj z.point) = 1 := by
      obtain rfl | rfl := Int.units_eq_one_or ε <;> simp
    let φ := (X.p.map (j.point ≫ t.point)).hom
    refine DFunLike.congr_fun ((AlgHom.existsUnique_signs h2 φ hε₁).unique
      (y₁ := (X.p.map t.point).hom.comp e'.toAlgHom) (y₂ := φ.comp (Pi.evalAlgHom k _ ε))
      ⟨hC t, hu t fun δ ↦ (hε δ).trans ?_⟩ ⟨fun _ ↦ rfl, map_intCast φ ε⟩) w
    rw [Units.smul_def, Int.cast_smul_eq_zsmul]

end MainEquivalence

end
