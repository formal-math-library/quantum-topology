/-
The cross product with the step class of the line.
-/
import Canon.Lemmas.RelativeCohomology.CrossProduct
import Canon.Lemmas.RelativeCohomology.LineGenerator
import Canon.Lemmas.RelativeCohomology.TrivialLineCup

/-!
# The cross product with the step class of the line

For an open subset `S` of a space `X` the cross product with the step class of the line is a
bijection `H^n(X, S) → H^(n + 1)(X × ℝ, S × ℝ ∪ X × (ℝ ∖ 0))`.  Write `S'` for the last subset
and `T` for its part `S × ℝ ∪ X × (-∞, 0)`.  The pair `(X × ℝ, T)` has no cohomology, so the
connecting homomorphism `H^n(S', T) → H^(n + 1)(X × ℝ, S')` is bijective, and by excision and
homotopy so is the restriction `H^n(S', T) → H^n(X, S)` along `x ↦ (x, 1)`.  The cross product
is their composite up to the sign `(-1)^n`: if `χ` is the step cochain of the second coordinate
and `ξ` a cocycle of a class `a`, then `p^* ξ ⌣ δ χ = ± δ (p^* ξ ⌣ χ)`, and `p^* ξ ⌣ χ` is `ξ`
at the height `1` and zero at the height `-1`.

## Main results

* `AlgebraicTopology.relativeCohomology.subsingleton_prod_line_negative`: `(X × ℝ, T)` has no
  cohomology.
* `AlgebraicTopology.relativeCohomology.bijective_map_sectionOne`: the restriction to the
  height `1`.
* `AlgebraicTopology.relativeCohomology.map_sectionOne_eq_of_connecting_eq_crossProduct`: the
  comparison.
* `AlgebraicTopology.relativeCohomology.bijective_crossProduct_stepClass`.
-/

universe v w

open Set

namespace AlgebraicTopology

namespace relativeCohomology

variable (R : Type w) [CommRing R] {X : Type} [TopologicalSpace X]

/-- The product of a space with the line has no cohomology relative to a subset made of the
points over `S` and those with a negative height: it deforms into the negative heights. -/
theorem subsingleton_prod_line_negative (A : Type v) [AddCommGroup A] [Module R A] (S : Set X)
    (n : ℕ) :
    Subsingleton (relativeCohomology R (X × ℝ) A (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' Iio 0) n) := by
  refine subsingleton_of_homotopy (R := R) (A := A) n
    ⟨fun p => (p.2.1, (1 - (p.1 : ℝ)) * p.2.2 - p.1), by fun_prop⟩ (fun x => by simp)
    (fun t x hx => ?_) (fun x => Or.inr (by simp))
  rcases hx with hx | hx
  · exact Or.inl hx
  · refine Or.inr ?_
    have hx' : x.2 < 0 := hx
    change (1 - (t : ℝ)) * x.2 - t < 0
    rcases (t.2.1 : (0 : ℝ) ≤ t).eq_or_lt with h | h
    · rw [← h]
      linarith
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 t.2.2) hx'.le]

/-- The section of height `1`, into the points over `S` and those off the height `0`. -/
def sectionOne (S : Set X) :
    C(X, ↥(Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (X × ℝ))) :=
  ⟨fun x => ⟨(x, 1), Or.inr one_ne_zero⟩, by fun_prop⟩

/-- The section of height `1` maps `S` into the part of negative height or over `S`. -/
theorem mapsTo_sectionOne (S : Set X) :
    MapsTo (sectionOne S) S (Subtype.val ⁻¹' (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' Iio 0)) :=
  fun _ hx => Or.inl hx

/-- The restriction to the height `1` is bijective: excise the negative heights, and contract
the positive ones to `1`. -/
theorem bijective_map_sectionOne (A : Type v) [AddCommGroup A] [Module R A] {S : Set X}
    (hS : IsOpen S) (n : ℕ) :
    Function.Bijective (map R A n (sectionOne S) (mapsTo_sectionOne S)) := by
  set S' : Set (X × ℝ) := Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) with hS'
  set T : Set (X × ℝ) := Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' Iio 0 with hT
  have hTo : IsOpen T := (hS.preimage continuous_fst).union (isOpen_Iio.preimage continuous_snd)
  let ι : C(X × Ioi (0 : ℝ), ↥S') :=
    ⟨fun p => ⟨(p.1, p.2.1), Or.inr (ne_of_gt p.2.2)⟩, by fun_prop⟩
  have hι : Topology.IsEmbedding ι :=
    (Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal).codRestrict S' _
  have hrange : range ι = {q : ↥S' | 0 < q.1.2} := by
    ext q
    exact ⟨fun ⟨p, hp⟩ => hp ▸ p.2.2, fun hq => ⟨(q.1.1, ⟨q.1.2, hq⟩), Subtype.ext rfl⟩⟩
  have hcover : interior (range ι) ∪ interior (Subtype.val ⁻¹' T : Set ↥S') = univ := by
    have ho : IsOpen {q : ↥S' | 0 < q.1.2} :=
      isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
    rw [hrange, ho.interior_eq, (hTo.preimage continuous_subtype_val).interior_eq]
    refine eq_univ_of_forall fun q => ?_
    rcases q.2 with hq | hq
    · exact Or.inr (Or.inl hq)
    · rcases lt_or_gt_of_ne (hq : q.1.2 ≠ 0) with hq' | hq'
      · exact Or.inr (Or.inr hq')
      · exact Or.inl hq'
  let j : C(X, X × Ioi (0 : ℝ)) := ⟨fun x => (x, ⟨1, mem_Ioi.2 one_pos⟩), by fun_prop⟩
  let p : C(X × Ioi (0 : ℝ), X) := ⟨Prod.fst, continuous_fst⟩
  have hj : MapsTo j S (ι ⁻¹' (Subtype.val ⁻¹' T)) := fun _ hx => Or.inl hx
  have hp : MapsTo p (ι ⁻¹' (Subtype.val ⁻¹' T)) S := fun q hq =>
    hq.resolve_right fun hlt => lt_asymm (a := (0 : ℝ)) q.2.2 hlt
  have hm : MapsTo ι (ι ⁻¹' (Subtype.val ⁻¹' T)) (Subtype.val ⁻¹' T) := fun _ hx => hx
  have hbj : Function.Bijective (map R A n j hj) := by
    have key := map_eq_of_homotopy R A n (f := j.comp p) (g := ContinuousMap.id _) (hj.comp hp)
      (fun _ hx => hx)
      ⟨fun q => (q.2.1, ⟨(1 - (q.1 : ℝ)) + (q.1 : ℝ) * q.2.2.1, by
          rcases (q.1.2.1 : (0 : ℝ) ≤ q.1).eq_or_lt with h | h
          · rw [mem_Ioi, ← h]
            norm_num
          · exact mem_Ioi.2 (add_pos_of_nonneg_of_pos (sub_nonneg.2 q.1.2.2)
              (mul_pos h q.2.2.2))⟩), by fun_prop⟩
      (fun x => Prod.ext rfl (Subtype.ext (by simp [j, p])))
      (fun x => Prod.ext rfl (Subtype.ext (by simp))) (fun t x hx => Or.inl (hp hx))
    refine ⟨fun c c' h => ?_, fun c => ⟨map R A n p hp c, ?_⟩⟩
    · have hc := fun c => (LinearMap.congr_fun key c).trans
        (LinearMap.congr_fun (map_id R A _ n fun _ hx => hx) c)
      have h' := congrArg (map R A n p hp) h
      rw [map_map R A n j p hj hp c (hj.comp hp), map_map R A n j p hj hp c' (hj.comp hp), hc,
        hc] at h'
      exact h'
    · rw [map_map R A n p j hp hj c (hp.comp hj)]
      exact LinearMap.congr_fun (map_id R A _ n fun _ hx => hx) c
  have hcomp : map R A n (sectionOne S) (mapsTo_sectionOne S) =
      (map R A n j hj).comp (map R A n ι hm) :=
    LinearMap.ext fun c => (map_map R A n ι j hm hj c (mapsTo_sectionOne S)).symm
  rw [hcomp]
  exact hbj.comp (bijective_map_excision R A ι hι _ hcover n hm)

/-- **The comparison.**  If the connecting homomorphism sends a class `d` to the cross product of
`a` with the step class of the line, then `d` restricts at the height `1` to `(-1)^n a`. -/
theorem map_sectionOne_eq_of_connecting_eq_crossProduct {S : Set X} (hS : IsOpen S) {n : ℕ}
    (a : relativeCohomology R X R S n)
    (d : relativeCohomology R ↥(Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (X × ℝ)) R
      (Subtype.val ⁻¹' (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' Iio 0)) n)
    (h : connecting R R (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (X × ℝ))
        (Subtype.val ⁻¹' (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' Iio 0)) n d =
      crossProduct R (isOpen_preimage_fst_of_isOpen hS ({0}ᶜ : Set ℝ))
        (isOpen_preimage_snd_of_isOpen S (B := ({0}ᶜ : Set ℝ)) isOpen_compl_singleton) a
        (stepClass R continuous_id id_ne_zero_of_mem_compl_zero)) :
    map R R n (sectionOne S) (mapsTo_sectionOne S) d = (-1 : ℤ) ^ n • a := by
  obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  have hz : ∀ x ∈ (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (X × ℝ)), ((id : ℝ → ℝ) ∘ (Prod.snd : X × ℝ → ℝ)) x ≠ 0 := fun _ hx => hx
  rw [crossProduct_apply, relativeCohomology.map_mk,
    map_stepClass R ⟨Prod.snd, continuous_snd⟩ (mapsTo_preimage Prod.snd ({0}ᶜ : Set ℝ))
      continuous_id id_ne_zero_of_mem_compl_zero
      (show Continuous ((id : ℝ → ℝ) ∘ (Prod.snd : X × ℝ → ℝ)) from continuous_snd) hz,
    stepClass] at h
  obtain ⟨χ, hχ, ⟨θ', hθ, hθe⟩, he⟩ := exists_triadCupProduct_mk (LinearMap.mul R R)
    (isOpen_preimage_fst_of_isOpen hS ({0}ᶜ : Set ℝ))
    (isOpen_preimage_snd_of_isOpen S (B := ({0}ᶜ : Set ℝ)) isOpen_compl_singleton)
    (relativeCocycleMap R R n ⟨Prod.fst, continuous_fst⟩ (mapsTo_preimage Prod.fst S) ξ)
    ⟨_, singularCoboundary_stepCochain_mem R
      (show Continuous ((id : ℝ → ℝ) ∘ (Prod.snd : X × ℝ → ℝ)) from continuous_snd) hz⟩
  let θ : singularCochain (X × ℝ) R n := θ'
  have hθU : θ ∈ relativeCochains R (X × ℝ) R (Prod.fst ⁻¹' S) n := hθ.1
  have hθV : θ ∈ relativeCochains R (X × ℝ) R (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) n := hθ.2
  replace h := h.trans he
  rw [connecting_mk, relativeCohomology.mk_eq_mk_iff] at h
  obtain ⟨μ, hμ, hμe⟩ := mem_relativeCoboundaries_succ_iff.1 h
  change singularCoboundary R (X × ℝ) R n θ = _ at hθe
  change singularCoboundary R (X × ℝ) R n μ = singularCoboundary R (X × ℝ) R n
    (singularCochainExtend R R n ((ContinuousMap.id (X × ℝ)).restrict ((Prod.fst ⁻¹' S : Set (X × ℝ)) ∪ (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (X × ℝ))))
      (ψ : singularCochain ↥((Prod.fst ⁻¹' S : Set (X × ℝ)) ∪ (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (X × ℝ))) R n)) - χ at hμe
  set pξ : singularCochain (X × ℝ) R n :=
    singularCochainMap R R n ⟨Prod.fst, continuous_fst⟩ (ξ : singularCochain X R n) with hpξ
  set step : singularCochain (X × ℝ) R 0 :=
    stepCochain R ((id : ℝ → ℝ) ∘ (Prod.snd : X × ℝ → ℝ)) with hstep
  set E : singularCochain (X × ℝ) R n :=
    singularCochainExtend R R n ((ContinuousMap.id (X × ℝ)).restrict ((Prod.fst ⁻¹' S : Set (X × ℝ)) ∪ (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (X × ℝ))))
      (ψ : singularCochain ↥((Prod.fst ⁻¹' S : Set (X × ℝ)) ∪ (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (X × ℝ))) R n) with hE
  set P : singularCochain (X × ℝ) R n := cochainCup (LinearMap.mul R R) n 0 pξ step with hP
  have hpξ0 : singularCoboundary R (X × ℝ) R n pξ = 0 := by
    rw [hpξ, ← singularCochainMap_singularCoboundary, (mem_relativeCocycles_iff.1 ξ.2).2,
      map_zero]
  have hPd : singularCoboundary R (X × ℝ) R n P = (-1 : ℤ) ^ n •
      cochainCup (LinearMap.mul R R) n 1 pξ (singularCoboundary R (X × ℝ) R 0 step) := by
    have hL := singularCoboundary_cochainCupAux (LinearMap.mul R R) n 0 pξ step
    rw [hpξ0, map_zero, LinearMap.zero_apply, zero_add] at hL
    exact hL
  have hpm : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  set κ : singularCochain (X × ℝ) R n := E - μ - θ - (-1 : ℤ) ^ n • P with hκ
  have hκmem : κ ∈ relativeCocycles R (X × ℝ) R (Prod.fst ⁻¹' S : Set (X × ℝ)) n := by
    refine mem_relativeCocycles_iff.2 ⟨?_, ?_⟩
    · refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
        (relativeCochains_le_of_subset subset_union_left n (extend_mem_relativeCochains ψ.2.1))
        (relativeCochains_le_of_subset subset_union_left n hμ)) hθU)
        (zsmul_mem ?_ _)
      exact cochainCup_mem_relativeCochains_left _ 0
        (relativeCocycleMap R R n ⟨Prod.fst, continuous_fst⟩ (mapsTo_preimage Prod.fst S)
          ξ).2.1 _
    · rw [hκ, map_sub, map_sub, map_sub, map_zsmul, hPd, hμe, hθe, smul_smul, hpm, one_smul]
      simp only [sub_sub_cancel]
      exact sub_self _
  let k : ℝ → C(X, X × ℝ) := fun t => ⟨fun x => (x, t), by fun_prop⟩
  have hk : ∀ t, MapsTo (k t) S (Prod.fst ⁻¹' S : Set (X × ℝ)) := fun _ _ hx => hx
  have hkey : ∀ (t : ℝ) (ht : t ≠ 0),
      singularCochainMap R R n (k t) κ = singularCochainMap R R n (k t) E -
        (-1 : ℤ) ^ n • ((if 0 < t then (1 : R) else 0) • (ξ : singularCochain X R n)) := by
    intro t ht
    rw [hκ, map_sub, map_sub, map_sub, map_zsmul,
      singularCochainMap_eq_zero_of_mem_relativeCochains (k t) (fun _ => Or.inr ht) hμ,
      singularCochainMap_eq_zero_of_mem_relativeCochains (k t) (fun _ => (ht : t ∈ ({0}ᶜ : Set ℝ)))
        hθV, sub_zero, sub_zero]
    congr 2
    refine (singularCochainMap_cochainCup (k t) (LinearMap.mul R R) n 0 pξ step).trans ?_
    have h1 : singularCochainMap R R n (k t) pξ = (ξ : singularCochain X R n) := by
      rw [hpξ, ← LinearMap.comp_apply, ← singularCochainMap_comp,
        show (⟨Prod.fst, continuous_fst⟩ : C(X × ℝ, X)).comp (k t) = ContinuousMap.id X from rfl,
        singularCochainMap_id, LinearMap.id_apply]
    have h2 : singularCochainMap R R 0 (k t) step = fun _ => if 0 < t then 1 else 0 := by
      rw [hstep, singularCochainMap_stepCochain]
      rfl
    rw [h1, h2]
    funext s
    exact (cochainCup_const_right (LinearMap.mul R R) n _ _ s).trans (mul_comm _ _)
  have h1 : singularCochainMap R R n (k 1) E =
      singularCochainMap R R n (sectionOne S) (ψ : singularCochain ↥((Prod.fst ⁻¹' S : Set (X × ℝ)) ∪ (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (X × ℝ))) R n) := by
    rw [hE, show k 1 = ((ContinuousMap.id (X × ℝ)).restrict ((Prod.fst ⁻¹' S : Set (X × ℝ)) ∪ (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (X × ℝ)))).comp (sectionOne S) from rfl,
      singularCochainMap_comp, LinearMap.comp_apply,
      singularCochainMap_singularCochainExtend n _ (restrict_id_injective _)]
  have h2 : singularCochainMap R R n (k (-1)) E = 0 :=
    singularCochainMap_eq_zero_of_mem_relativeCochains (T := Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' Iio 0) (k (-1))
      (fun _ => Or.inr (show (-1 : ℝ) < 0 by norm_num)) (extend_mem_relativeCochains ψ.2.1)
  have hh := LinearMap.congr_fun (map_eq_of_homotopy R R n (hk 1) (hk (-1))
    ⟨fun p => (p.2, 1 - 2 * (p.1 : ℝ)), by fun_prop⟩ (fun x => by simp [k])
    (fun x => Prod.ext rfl (show (1 : ℝ) - 2 * ((1 : unitInterval) : ℝ) = -1 by norm_num))
    fun _ _ hx => hx) (Submodule.Quotient.mk ⟨κ, hκmem⟩)
  rw [relativeCohomology.map_mk, relativeCohomology.map_mk,
    relativeCohomology.mk_eq_mk_iff] at hh
  change singularCochainMap R R n (k 1) κ - singularCochainMap R R n (k (-1)) κ ∈ _ at hh
  rw [hkey 1 one_ne_zero, hkey (-1) (by norm_num), h1, h2, if_pos one_pos, one_smul,
    if_neg (by norm_num), zero_smul, smul_zero, sub_self, sub_zero] at hh
  rw [relativeCohomology.map_mk, ← Submodule.Quotient.mk_smul, relativeCohomology.mk_eq_mk_iff]
  exact hh

/-- **The cross product with the step class of the line is bijective.** -/
theorem bijective_crossProduct_stepClass {S : Set X} (hS : IsOpen S) (n : ℕ) :
    Function.Bijective fun a : relativeCohomology R X R S n =>
      crossProduct R (isOpen_preimage_fst_of_isOpen hS ({0}ᶜ : Set ℝ))
        (isOpen_preimage_snd_of_isOpen S (B := ({0}ᶜ : Set ℝ)) isOpen_compl_singleton) a
        (stepClass R continuous_id id_ne_zero_of_mem_compl_zero) := by
  have hb := bijective_connecting_of_subsingleton (R := R) (A := R)
    (S := (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (X × ℝ)))
    (T := Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' Iio 0)
    (union_subset_union_right _ (preimage_mono fun _ hx => ne_of_lt hx))
    (subsingleton_prod_line_negative R R S) n
  have hj := bijective_map_sectionOne R R hS n
  have hpm : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  constructor
  · intro a a' h
    obtain ⟨d, hd⟩ := hb.2 (crossProduct R (isOpen_preimage_fst_of_isOpen hS ({0}ᶜ : Set ℝ))
      (isOpen_preimage_snd_of_isOpen S (B := ({0}ᶜ : Set ℝ)) isOpen_compl_singleton) a
      (stepClass R continuous_id id_ne_zero_of_mem_compl_zero))
    have h1 := map_sectionOne_eq_of_connecting_eq_crossProduct R hS a d hd
    have h2 := map_sectionOne_eq_of_connecting_eq_crossProduct R hS a' d (hd.trans h)
    have h3 := congrArg (fun x => (-1 : ℤ) ^ n • x) (h1.symm.trans h2)
    simpa [smul_smul, hpm] using h3
  · intro c
    obtain ⟨d, rfl⟩ := hb.2 c
    refine ⟨(-1 : ℤ) ^ n • map R R n (sectionOne S) (mapsTo_sectionOne S) d, ?_⟩
    obtain ⟨d', hd'⟩ := hb.2 (crossProduct R (isOpen_preimage_fst_of_isOpen hS ({0}ᶜ : Set ℝ))
      (isOpen_preimage_snd_of_isOpen S (B := ({0}ᶜ : Set ℝ)) isOpen_compl_singleton)
      ((-1 : ℤ) ^ n • map R R n (sectionOne S) (mapsTo_sectionOne S) d)
      (stepClass R continuous_id id_ne_zero_of_mem_compl_zero))
    have h1 := map_sectionOne_eq_of_connecting_eq_crossProduct R hS _ d' hd'
    rw [smul_smul, hpm, one_smul] at h1
    exact hd'.symm.trans (congrArg _ (hj.1 h1))

end relativeCohomology

end AlgebraicTopology
