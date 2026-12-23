/-
A homomorphism of a surface group that is an isomorphism on finite solvable quotients has a left
inverse.
-/
import Canon.Lemmas.TwistedAlexander.Detection.RelatorChain
import Canon.Lemmas.TwistedAlexander.Detection.Retraction
import Canon.Lemmas.TwistedAlexander.Detection.SurfaceRelatorIdeal

/-!
# The retraction onto a surface group

Derivations on a surface group are free up to the Fox row of its relator, so the Fox rows of the
words that land in it are solvable up to that row in finite solvable quotients.  Its finite covers
have rank at least two, so every open set of characters of a stage has one that vanishes on a
primitive element of the surface group, and the right ideal of the relator reaches all elements
of the surface group.  So the product criterion up to a relation applies.

* `TwistedAlexanderB.Detection.exists_leftInverse_of_surfaceRelator`
-/

noncomputable section

open MonoidAlgebra Group.GroupAlgebraCompletion

namespace TwistedAlexanderB.Detection

/-- Two integers have a nonzero primitive relation. -/
theorem exists_primitive_relation (a b : ℤ) :
    ∃ p q u v : ℤ, p * a + q * b = 0 ∧ p * u + q * v = 1 := by
  by_cases h : Int.gcd b a = 0
  · obtain ⟨hb, ha⟩ := Int.gcd_eq_zero_iff.1 h
    exact ⟨1, 0, 1, 0, by simp [ha, hb]⟩
  set d : ℤ := ((Int.gcd b a : ℕ) : ℤ) with hd
  have hd0 : d ≠ 0 := by simpa [hd] using h
  obtain ⟨b', hb'⟩ := Int.gcd_dvd_left b a
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_right b a
  refine ⟨b', -a', Int.gcdA b a, -Int.gcdB b a, ?_, mul_left_cancel₀ hd0 ?_⟩
  · linear_combination b' * ha' - a' * hb'
  · linear_combination -(Int.gcdA b a) * hb' - (Int.gcdB b a) * ha' - Int.gcd_eq_gcd_ab b a

variable {A B : Type} [Group A] [Group B] (f : A →* B)
  (hbij : ∀ (S : Type) [Group S] [Finite S] [Group.IsSolvable S],
    Function.Bijective fun β : B →* S => β.comp f)
  [Group.FG B]
  (hcond : ∀ (S : Type) [Group S] [Finite S] [Group.IsSolvable S] (β : B →* S),
    f.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧ ⁅β.ker, β.ker⁆.comap f ≤ ⁅β.ker.comap f, β.ker.comap f⁆)

include hcond in
/-- Open sets of characters of a stage of the residual quotient contain one with, on every coset,
an element of the image of `A` that is primitive in the stage and has height zero. -/
theorem exists_mem_forall_exists_primitive
    (hrank : ∀ (L : Subgroup A) [L.Normal] [L.FiniteIndex],
      ∃ (e₀ e₁ : L) (η₀ η₁ : L →* Multiplicative ℤ), η₀ e₀ = Multiplicative.ofAdd 1 ∧
        η₀ e₁ = 1 ∧ η₁ e₀ = 1 ∧ η₁ e₁ = Multiplicative.ofAdd 1)
    (n : ℕ) {U : Set (VirtualFibring.RealChars (pStage 2 (B ⧸ pResidual 2 B) n))}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ ψ ∈ U, ∀ c : (B ⧸ pResidual 2 B) ⧸ pStage 2 (B ⧸ pResidual 2 B) n,
      ∃ (τ : pStage 2 (B ⧸ pResidual 2 B) n)
        (θ : pStage 2 (B ⧸ pResidual 2 B) n →* Multiplicative ℤ),
        θ τ = Multiplicative.ofAdd 1 ∧
        (τ : B ⧸ pResidual 2 B) ∈ ((QuotientGroup.mk' (pResidual 2 B)).comp f).range ∧
        ∀ g : B ⧸ pResidual 2 B, (g : (B ⧸ pResidual 2 B) ⧸ _) = c →
          ∀ hk : g * τ * g⁻¹ ∈ pStage 2 (B ⧸ pResidual 2 B) n, ψ.1 ⟨_, hk⟩ = 0 := by
  let q := QuotientGroup.mk' (pResidual 2 B)
  let N := pStage 2 (B ⧸ pResidual 2 B) n
  let L' := N.comap q
  have : N.FiniteIndex := finiteIndex_pStage n
  have : Group.FG (B ⧸ pResidual 2 B) :=
    Group.fg_of_surjective (f := q) (QuotientGroup.mk'_surjective _)
  have : L'.FiniteIndex :=
    ⟨by
      rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
      exact Subgroup.FiniteIndex.index_ne_zero⟩
  let L := L'.comap f
  have : L.FiniteIndex := by
    simp only [L]
    rw [← QuotientGroup.ker_mk' L', MonoidHom.comap_ker]
    infer_instance
  obtain ⟨e₀, e₁, η₀, η₁, h00, h01, h10, h11⟩ := hrank L
  obtain ⟨Θ₀, hΘ₀⟩ := exists_hom_pStage f hcond 2 n η₀
  obtain ⟨Θ₁, hΘ₁⟩ := exists_hom_pStage f hcond 2 n η₁
  let j : L →* N := MonoidHom.mk' (fun a => ⟨q (f a), a.2⟩) fun a b => Subtype.ext (by simp)
  obtain ⟨ψ₁, hψ₁, k₁, hk₁⟩ := VirtualFibring.exists_ne_zero_mem hU hne
    ⟨VirtualFibring.RealChars.ofInt 1 Θ₀, j e₀, by
      show (1 : ℝ) * ((Θ₀ (j e₀)).toAdd : ℤ) ≠ 0
      rw [show Θ₀ (j e₀) = Multiplicative.ofAdd 1 from (hΘ₀ e₀).symm.trans h00]
      simp⟩
  obtain ⟨c₀, χ, -, -, hχU⟩ := VirtualFibring.exists_ofInt_mem hU hψ₁ hk₁
  obtain ⟨p, r, u, v, hpr, huv⟩ :=
    exists_primitive_relation (χ (j e₀)).toAdd (χ (j e₁)).toAdd
  let t : L := e₀ ^ p * e₁ ^ r
  have hχt : χ (j t) = 1 := Multiplicative.toAdd.injective (by
    simp [t, map_mul, map_zpow, hpr])
  let Θ : N →* Multiplicative ℤ := Θ₀ ^ u * Θ₁ ^ v
  have hΘt : Θ (j t) = Multiplicative.ofAdd 1 := by
    have h0 : ∀ a, Θ₀ (j a) = η₀ a := fun a => (hΘ₀ a).symm
    have h1 : ∀ a, Θ₁ (j a) = η₁ a := fun a => (hΘ₁ a).symm
    refine Multiplicative.toAdd.injective ?_
    show (Θ₀ (j t) ^ u * Θ₁ (j t) ^ v).toAdd = 1
    rw [h0, h1]
    simp only [t, map_mul, map_zpow, h00, h01, h10, h11, one_zpow, mul_one, one_mul, toAdd_mul,
      toAdd_zpow, toAdd_ofAdd, smul_eq_mul]
    linear_combination huv
  refine ⟨_, hχU, fun c => ?_⟩
  obtain ⟨a, rfl⟩ := (bijective_abelianization_pStage f hcond 2 n).2 c
  have hmem : q (f (a⁻¹ * t * a)) ∈ N := by
    simpa using (inferInstance : N.Normal).conj_mem' _ t.2 (q (f a))
  refine ⟨⟨q (f (a⁻¹ * t * a)), hmem⟩, Θ.comp (MulAut.conjNormal (H := N) (q (f a))).toMonoidHom,
    ?_, ⟨_, rfl⟩, fun g hg hk => ?_⟩
  · refine Eq.trans ?_ hΘt
    refine congrArg Θ (Subtype.ext ?_)
    simp [j, mul_assoc]
  · have hk' : g * (q (f a))⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hg]
      exact mul_inv_cancel _
    rw [show (⟨_, hk⟩ : N) = ⟨_, hk'⟩ * j t * (⟨_, hk'⟩ : N)⁻¹ from
      Subtype.ext (by simp [j, mul_assoc, q])]
    simp [VirtualFibring.RealChars.ofInt, hχt]

include hbij hcond in
/-- **The retraction onto a surface group.**  A homomorphism from the group of a surface relator
with residual `2`-finiteness, liftable characters, torsion-free augmentation quotients and finite
covers of rank at least two has a left inverse if it gives bijections on homomorphisms to finite
solvable groups and satisfies the two conditions at their kernels. -/
theorem exists_leftInverse_of_surfaceRelator {g : ℕ}
    (e : PresentedGroup {Surface.surfaceRelator g} ≃* A)
    (hA : ∀ a : A, a ≠ 1 → ∃ (P : Type) (_ : Group P) (_ : Finite P) (σ : A →* P),
      IsPGroup 2 P ∧ σ a ≠ 1)
    (hlift : ∀ (L : Subgroup A) [L.Normal] [L.FiniteIndex] (χ : L →* Multiplicative (ZMod 2)),
      ∃ Θ : L →* Multiplicative ℤ,
        (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).comp Θ = χ)
    (htf : ∀ (n : ℕ) (m : ℤ) (x : MonoidAlgebra ℤ A),
      m ≠ 0 → m • x ∈ augIdeal ℤ A ^ n → x ∈ augIdeal ℤ A ^ n)
    (hrank : ∀ (L : Subgroup A) [L.Normal] [L.FiniteIndex],
      ∃ (e₀ e₁ : L) (η₀ η₁ : L →* Multiplicative ℤ), η₀ e₀ = Multiplicative.ofAdd 1 ∧
        η₀ e₁ = 1 ∧ η₁ e₀ = 1 ∧ η₁ e₁ = Multiplicative.ofAdd 1) :
    ∃ r : B →* A, r.comp f = MonoidHom.id A := by
  classical
  let l := Fin g ⊕ Fin g
  have : Group.FG A := Group.fg_of_surjective
    (f := e.toMonoidHom.comp (PresentedGroup.mk {Surface.surfaceRelator g}))
    (e.surjective.comp (QuotientGroup.mk'_surjective _))
  obtain ⟨N, x, hgen⟩ : ∃ (N : ℕ) (x : Fin N → B), Subgroup.closure (Set.range x) = ⊤ := by
    obtain ⟨S, hS⟩ := Group.fg_def.1 (inferInstance : Group.FG B)
    refine ⟨S.card, fun i => S.equivFin.symm i, ?_⟩
    rw [Set.range_comp' Subtype.val S.equivFin.symm, Equiv.range_eq_univ, Set.image_univ,
      Subtype.range_val]
    exact hS
  let q := QuotientGroup.mk' (pResidual 2 B)
  have : Group.FG (B ⧸ pResidual 2 B) :=
    Group.fg_of_surjective (f := q) (QuotientGroup.mk'_surjective _)
  let π : FreeGroup l →* A := e.toMonoidHom.comp (PresentedGroup.mk {Surface.surfaceRelator g})
  have hπ : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hπR : π (Surface.surfaceRelator g) = 1 := by
    show e (PresentedGroup.mk _ (Surface.surfaceRelator g)) = 1
    rw [PresentedGroup.one_of_mem (rels := {Surface.surfaceRelator g}) (Set.mem_singleton _),
      map_one]
  let f' : FreeGroup l →* B := f.comp π
  let y : l → B ⧸ pResidual 2 B := fun i => q (f' (FreeGroup.of i))
  have hy : ∀ u, FreeGroup.lift y u = q (f' u) := fun u =>
    DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift y) (q.comp f') fun i => by simp [y]) u
  have hx : ∀ w, FreeGroup.lift (q ∘ x) w = q (FreeGroup.lift x w) := fun w =>
    DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift (q ∘ x)) (q.comp (FreeGroup.lift x))
      fun i => by simp) w
  let κ := {w : FreeGroup (Fin N) // ∃ u, FreeGroup.lift x w = f' u}
  choose lf hlf using fun r : κ => r.2
  let ρ : Matrix κ (Fin N) (MonoidAlgebra ℤ (B ⧸ pResidual 2 B)) := fun r j =>
    foxRow (q ∘ x) r.1 j
  let P : Matrix κ l (MonoidAlgebra ℤ (B ⧸ pResidual 2 B)) := fun r i => foxRow y (lf r) i
  let R : l → MonoidAlgebra ℤ (B ⧸ pResidual 2 B) := foxRow y (Surface.surfaceRelator g)
  refine exists_leftInverse_of_mem_range f hbij hcond hA hlift htf x (by rw [hgen, sup_top_eq])
    fun hbi hch k => ?_
  have hrange : Subgroup.closure (Set.range y) = (q.comp f).range := by
    rw [← FreeGroup.range_lift_eq_closure, show FreeGroup.lift y = (q.comp f).comp π from
      MonoidHom.ext fun u => hy u, MonoidHom.range_comp, MonoidHom.range_eq_top.2 hπ,
      ← MonoidHom.range_eq_map]
  rw [← hrange]
  refine mem_closure_of_relator_of_biOrderable hbi hch pStage_zero (fun _ => inferInstance)
    (fun i => finiteIndex_pStage i) (fun i => ⟨i, derivedSeries_le_pStage i⟩) (q ∘ x) y ρ P R
    (fun r => ?_) ?_ (fun S _ _ _ β i => ?_) (fun S _ _ _ β => ?_) (fun m U hU hne => ?_) k
  · refine ((sum_foxRow_mul_sub_one (q ∘ x) r.1).trans ?_).trans
      (sum_foxRow_mul_sub_one y (lf r)).symm
    rw [hx, hy, hlf]
  · refine (sum_foxRow_mul_sub_one y (Surface.surfaceRelator g)).trans ?_
    rw [hy, show f' (Surface.surfaceRelator g) = f (π (Surface.surfaceRelator g)) from rfl, hπR,
      map_one, map_one, ← MonoidAlgebra.one_def, sub_self]
  · -- spanning
    have htop := (hcond S (β.comp q)).1
    have hr : f'.range = f.range := by
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 hπ, ← MonoidHom.range_eq_map]
    rw [← hr] at htop
    refine Submodule.span_mono ?_ (single_mem_span_foxRow f' q x hgen htop i)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw.elim (fun ⟨l, h⟩ => ⟨_, h⟩) fun h => ⟨1, h.trans f'.map_one.symm⟩⟩, rfl⟩
  · -- solutions up to the relator from derivations
    obtain ⟨htop, hker⟩ := hcond S (β.comp q)
    let W := l → MonoidAlgebra ℤ S
    let Rel : Submodule (MonoidAlgebra ℤ S) W :=
      Submodule.span (MonoidAlgebra ℤ S) {fun i => mapDomainRingHom ℤ β (R i)}
    let E := Multiplicative (W ⧸ Rel) ⋊[moduleAut (W ⧸ Rel)] S
    let v : l → W ⧸ Rel := fun i => Rel.mkQ (Pi.single i 1)
    let F : l → E := fun i => ⟨Multiplicative.ofAdd (v i), β (y i)⟩
    have hsum : ∀ u, ((FreeGroup.lift F) u).left.toAdd =
        Rel.mkQ fun i => mapDomainRingHom ℤ β (foxRow y u i) := fun u => by
      refine (left_lift_eq (W ⧸ Rel) y β v u).trans ?_
      simp only [v, ← map_smul, ← map_sum]
      refine congrArg _ (funext fun i => ?_)
      refine (Finset.sum_apply _ _ _).trans ((Finset.sum_eq_single i (fun j _ hj => ?_)
        (by simp)).trans ?_)
      · show _ * (Pi.single j 1 : l → MonoidAlgebra ℤ S) i = 0
        rw [Pi.single_eq_of_ne hj.symm, mul_zero]
      · show _ * (Pi.single i 1 : l → MonoidAlgebra ℤ S) i = _
        rw [Pi.single_eq_same, mul_one]
    have hF : ∀ r ∈ ({Surface.surfaceRelator g} : Set (FreeGroup l)), FreeGroup.lift F r = 1 := by
      rintro r rfl
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) ?_
      · rw [hsum, SemidirectProduct.one_left, toAdd_one, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_span_singleton_self _
      · refine (DFunLike.congr_fun (FreeGroup.ext_hom (SemidirectProduct.rightHom.comp
          (FreeGroup.lift F)) ((β.comp q).comp f') fun i => by simp [F, y]) _).trans ?_
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply,
          show f' (Surface.surfaceRelator g) = f (π (Surface.surfaceRelator g)) from rfl, hπR,
          map_one, map_one, map_one, SemidirectProduct.one_right]
    let α : A →* E := (PresentedGroup.toGroup hF).comp e.symm.toMonoidHom
    have hαπ : ∀ u, α (π u) = FreeGroup.lift F u := fun u =>
      DFunLike.congr_fun (FreeGroup.ext_hom (α.comp π) (FreeGroup.lift F) fun i => by
        simp [α, π]
        exact PresentedGroup.toGroup.of (f := F) hF) u
    obtain ⟨γ, ⟨hγ, hγπ⟩, -⟩ := f.existsUnique_lift_of_sup_commutator (β.comp q)
      (SemidirectProduct.rightHom : E →* S) (ker_rightHom_commutator_eq_bot (W ⧸ Rel)) htop hker α
      (MonoidHom.ext fun a => by
        obtain ⟨u, rfl⟩ := hπ a
        rw [MonoidHom.comp_apply, hαπ]
        exact DFunLike.congr_fun (FreeGroup.ext_hom (SemidirectProduct.rightHom.comp
          (FreeGroup.lift F)) (((β.comp q).comp f)|>.comp π) fun i => by simp [F, y, f']) u)
    choose w hw using fun j => Submodule.Quotient.mk_surjective Rel (γ (x j)).left.toAdd
    have hr : ∀ r : κ, ∃ z : MonoidAlgebra ℤ S, ∀ i, mapDomainRingHom ℤ β (P r i) =
        ∑ j, mapDomainRingHom ℤ β (ρ r j) * w j i + z * mapDomainRingHom ℤ β (R i) := fun r => by
      have e1 : (γ (FreeGroup.lift x r.1)).left.toAdd =
          ∑ j, mapDomainRingHom ℤ β (ρ r j) • (γ (x j)).left.toAdd := by
        have e : γ.comp (FreeGroup.lift x) = FreeGroup.lift fun j =>
            (⟨(γ (x j)).left, β (q (x j))⟩ : E) := FreeGroup.ext_hom _ _ fun j => by
          rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
          exact SemidirectProduct.ext rfl (DFunLike.congr_fun hγπ (x j))
        rw [← MonoidHom.comp_apply γ, e]
        exact left_lift_eq (W ⧸ Rel) (q ∘ x) β (fun j => (γ (x j)).left.toAdd) r.1
      rw [hlf, show γ (f' (lf r)) = α (π (lf r)) from DFunLike.congr_fun hγ _, hαπ, hsum] at e1
      simp only [← hw, ← Submodule.mkQ_apply, ← map_smul, ← map_sum] at e1
      obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.eq Rel).1 e1)
      refine ⟨z, fun i => ?_⟩
      have e : (∑ j, mapDomainRingHom ℤ β (ρ r j) • w j : W) i =
          ∑ j, mapDomainRingHom ℤ β (ρ r j) * w j i := Finset.sum_apply _ _ _
      rw [← e]
      exact sub_eq_iff_eq_add'.1 (congrFun hz i).symm
    choose z hz using hr
    exact ⟨w, z, hz⟩
  · -- characters
    obtain ⟨ψ, hψ, hc⟩ := exists_mem_forall_exists_primitive f hcond hrank m hU hne
    refine ⟨ψ, hψ, fun c => ?_⟩
    obtain ⟨τ, θ, hθ, hτ, hψτ⟩ := hc c
    obtain ⟨v, hv⟩ := exists_sum_foxRow_surfaceRelator_mul y (hrange.symm ▸ hτ)
    exact ⟨τ, θ, v, hθ, hψτ, hv⟩

end TwistedAlexanderB.Detection
