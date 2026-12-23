/-
Representatives of the blocks over a point of the torus of a covering group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CoveringWeyl
import Canon.Lemmas.StatementNotions.GenusOne.FixedBlock
import Canon.Lemmas.StatementNotions.GenusOne.PointStabiliser
import Canon.Lemmas.StatementNotions.GenusOne.SmallDefectCharacter

/-!
# Representatives of the blocks over a point

Let `f : Λ →+ M` embed the weights of a reductive group in those of a covering group with simply
connected derived group. The blocks over a point `s` of the torus of the covering group are the
orbits of the Weyl group on the `l`-th roots of `s`. An element `v` of the Weyl group that fixes
regular points near the image of `s` fixes a point in each orbit that it preserves, up to the kernel
of the covering.

## Main results

* `StatementNotions.GenusOne.FixesRegular.exists_representatives`
-/

open ChainFactorization Multiplicative QuantumGroup FurtherNotions.QuantumGroup.ReductiveDatum

namespace StatementNotions.GenusOne

/-- The orbits of a group on the roots of a point, with representatives that have a given property
if possible. One of them is a given root `b` with this property. -/
private theorem exists_orbitRepresentatives {M : Type} [AddCommGroup M] [Module.Finite ℤ M] {l : ℕ}
    (hl : l ≠ 0) (s : Multiplicative M →* ℂˣ) (W : Subgroup (M ≃ₗ[ℤ] M))
    (P : (Multiplicative M →* ℂˣ) → Prop) {b : Multiplicative M →* ℂˣ} (hb : b ^ l = s)
    (hbP : P b) :
    ∃ (ι : Type) (_ : Finite ι) (c : ι → Multiplicative M →* ℂˣ), (∀ i, c i ^ l = s) ∧
      (∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j) ∧
      (∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d) ∧
      (∀ i, ∀ w ∈ W, movePoint w (c i) ^ l = s → P (movePoint w (c i)) → P (c i)) ∧
      ∃ i, c i = b := by
  let r : Setoid {c : Multiplicative M →* ℂˣ // c ^ l = s} :=
    { r := fun c d => ∃ w ∈ W, movePoint w c.1 = d.1
      iseqv := ⟨fun c => ⟨1, W.one_mem, movePoint_one _⟩, fun ⟨w, hw, h⟩ => ⟨w⁻¹, W.inv_mem hw, by
        rw [← h, ← movePoint_mul, inv_mul_cancel, movePoint_one]⟩, fun ⟨w, hw, h⟩ ⟨v, hv, h'⟩ =>
          ⟨v * w, W.mul_mem hv hw, by rw [movePoint_mul, h, h']⟩⟩ }
  have : Finite {c : Multiplicative M →* ℂˣ // c ^ l = s} := finite_setOf_pow_eq hl s
  have h1 (i : Quotient r) : ∃ c, ⟦c⟧ = i ∧ (∀ d, ⟦d⟧ = i → P d.1 → P c.1) ∧
      (⟦⟨b, hb⟩⟧ = i → c.1 = b) := by
    by_cases hi : ⟦⟨b, hb⟩⟧ = i
    · exact ⟨_, hi, fun _ _ _ => hbP, fun _ => rfl⟩
    by_cases h : ∃ d, ⟦d⟧ = i ∧ P d.1
    · obtain ⟨d, hd, hP⟩ := h
      exact ⟨d, hd, fun _ _ _ => hP, fun h => (hi h).elim⟩
    · exact ⟨i.out, i.out_eq, fun d hd hP => (h ⟨d, hd, hP⟩).elim, fun h => (hi h).elim⟩
  choose c hc hP hcb using h1
  refine ⟨Quotient r, inferInstance, fun i => (c i).1, fun i => (c i).2, fun i j w hw h => ?_,
    fun d hd => ⟨_, Quotient.exact (hc ⟦⟨d, hd⟩⟧)⟩, fun i w hw h hPw => hP i ⟨_, h⟩ ?_ hPw,
    _, hcb _ rfl⟩
  · rw [← hc i, ← hc j]
    exact Quotient.sound ⟨w, hw, h⟩
  · exact (Quotient.sound (s := r) (a := c i) (b := ⟨_, h⟩) ⟨w, hw, rfl⟩).symm.trans (hc i)

/-- **Representatives of the blocks** over a point of the torus of a covering group: every orbit
that an element `v` preserves has a representative that `v` fixes, as a point of the group.  One of
them is the central character of a character `b` of small defect. -/
theorem FixesRegular.exists_representatives {I : Type} [Fintype I] [DecidableEq I] {Λ M : Type}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M} {f : Λ →+ M}
    (hC : G'.cartan = G.cartan) (hf : Function.Injective f)
    (hroot : ∀ i, f (G.root i) = G'.root i) (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x)
    (hG' : ∀ μ : I → ℤ, ∃ x, ∀ i, G'.coroot i x = μ i) {q : ℂˣ}
    (hGq : SatisfiesRootOfUnityAssumption G q) {N : ℕ} (hNq : N.Coprime (orderOf q))
    (hM : ∀ y, N • y ∈ f.range) {s : Multiplicative M →* ℂˣ} {v : Λ ≃ₗ[ℤ] Λ}
    (hv : FixesRegular G (s.comp (AddMonoidHom.toMultiplicative f)) v) {W : Subgroup (M ≃ₗ[ℤ] M)}
    (hW : W = Subgroup.closure (Set.range (rootDatum G').reflection)) {v' : M ≃ₗ[ℤ] M}
    (hv' : ∀ x, v' (f x) = f (v x))
    -- a square root of the point, and a dominant weight that `v` fixes
    {t : Multiplicative M →* ℂˣ} (hts : ∀ x, (t x ^ 2)⁻¹ = s x) {μ : Λ} (hμ : v μ = μ)
    (hμ0 : ∀ i, 0 ≤ G.coroot i μ)
    (hμs : ∀ β, s (.ofAdd (f ((rootDatum G).root β))) = 1 → (rootDatum G).coroot' β μ ≠ 0) :
    ∃ (ι : Type) (_ : Finite ι) (c : ι → Multiplicative M →* ℂˣ), (∀ i, c i ^ orderOf q = s) ∧
      (∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j) ∧
      (∀ d, d ^ orderOf q = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d) ∧
      (∀ i, ∀ u ∈ pointStabiliser W s,
        (∀ x, movePoint (v' * u) (c i) (.ofAdd (f x)) = c i (.ofAdd (f x))) →
          ∀ x, c i (.ofAdd (f (v x))) = c i (.ofAdd (f x))) ∧
      (∃ (i : ι) (b : Multiplicative M →* ℂˣ), (∀ x, b x ^ orderOf q = t x) ∧
        HasSmallDefect G'.cartan q (orderOf q)
          (fun ν => (b (.ofAdd (Uq.rootSum G'.weightDatum ν)) : ℂ)) ∧
        (∀ x, c i x = (b x ^ 2 * q ^ G'.twoRhoCoweight x.toAdd)⁻¹) ∧
        ∀ x, c i (.ofAdd (f (v x))) = c i (.ofAdd (f x))) ∧
      ∀ c' : Multiplicative Λ →* ℂˣ, (∀ x, c' (.ofAdd x) ^ orderOf q = s (.ofAdd (f x))) →
        ∃ i, ∃ g ∈ pointWeylGroup G (s.comp (AddMonoidHom.toMultiplicative f)),
          ∀ x, c i (.ofAdd (f x)) = c' (.ofAdd (g x)) := by
  obtain ⟨b, b', hb, hb₀, hb', hbs, hbv⟩ :=
    hv.exists_covering_hasSmallDefect hC hf hroot hcoroot hGq hNq hM hts hμ hμ0 hμs
  obtain ⟨ι, hι, c, hc, hinj, hsurj, hP, i₀, rfl⟩ := exists_orbitRepresentatives
    hGq.isFrobeniusOrder.1.pos.ne' s W (fun c => ∀ x, c (.ofAdd (f (v x))) = c (.ofAdd (f x))) hbs
      hbv
  have hstab : pointStabiliser W s = pointWeylGroup G' s :=
    hW ▸ pointStabiliser_eq_pointWeylGroup hG' s
  refine ⟨ι, hι, c, hc, hinj, hsurj, fun i u hu h => ?_, ⟨i₀, b, hb, hb₀, hb', hbv⟩,
    fun c' hc' => ?_⟩
  · obtain ⟨⟨u₀, hu₀, h1⟩, -⟩ := exists_forall_apply_eq_of_covering hC hroot hcoroot (hstab ▸ hu)
    obtain ⟨g, hg, h2⟩ := hv.exists_fixed_root (c := (c i).comp (AddMonoidHom.toMultiplicative f))
      hGq (fun x => DFunLike.congr_fun (hc i) _) (conj_mem_pointWeylGroup hv.mem hv.apply_point hu₀)
      (fun x => by
        have h2 := h (v (u₀ x))
        rw [← hv', ← h1, movePoint_apply, toAdd_ofAdd,
          show (v' * u).symm (v' (u (f x))) = f x from (v' * u).symm_apply_apply _, h1, hv'] at h2
        refine Eq.trans ?_ h2.symm
        exact congrArg (fun y => c i (.ofAdd (f (v (u₀ y))))) (v.symm_apply_apply x))
    obtain ⟨g', hg', h3⟩ := exists_covering_forall_apply_eq hC hroot hcoroot hg
    rw [← hstab] at hg'
    refine hP i g'⁻¹ (W.inv_mem hg'.1) ?_ fun x => ?_
    · rw [← movePoint_pow, hc]
      exact ((pointStabiliser W s).inv_mem hg').2
    · change c i (.ofAdd (g' (f (v x)))) = c i (.ofAdd (g' (f x)))
      rw [h3, h3]
      exact h2 x
  · obtain ⟨d, hd, h1⟩ := exists_root_comp_eq hf hNq hM hc'
    obtain ⟨i, w, hw, h2⟩ := hsurj d hd
    have h3 : w ∈ pointStabiliser W s := ⟨hw, by
      rw [← hc i, movePoint_pow, h2, hd, hc]⟩
    obtain ⟨⟨g, hg, h4⟩, -⟩ := exists_forall_apply_eq_of_covering hC hroot hcoroot (hstab ▸ h3)
    refine ⟨i, g, hg, fun x => ?_⟩
    rw [← h1, ← h4, ← h2, movePoint_apply, toAdd_ofAdd, w.symm_apply_apply]

end StatementNotions.GenusOne
