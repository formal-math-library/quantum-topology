import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.EtaleCovers
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.InverseImageUnit

/-!
# Coverings and the Frobenius automorphism

Let `q` be a scheme over a quotient stack over a finite field `k`. An étale covering of the
extension of scalars of `q` has a refinement that the Frobenius automorphism preserves. So sections
of a quotient of a Weil sheaf lift locally over `k`.

## Main results

* `WebsterWilliamson.QuotientStack.exists_forall_comp_extendFrobenius`
* `WebsterWilliamson.QuotientStack.liftSieve_mem`
-/

open CategoryTheory Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

open LisseEtale invariants Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {m : ℕ} {q r : LisseEtale S k}

omit [S.IsAlgebraic] in
/-- Étale maps that cover a chart generate a covering sieve. -/
theorem generate_ofArrows_mem {p : Chart S F} {ι : Type} {P : ι → Chart S F} {f : ∀ a, P a ⟶ p}
    (hf : ∀ a, Chart.IsEtale (f a))
    (h : ∀ x, ∃ a, x ∈ Set.range (PrimeSpectrum.comap (f a).algHom.toRingHom)) :
    Sieve.generate (.ofArrows P f) ∈ etaleTopology S F p := fun x ↦ by
  obtain ⟨a, ha⟩ := h x
  exact ⟨P a, f a, ⟨P a, 𝟙 _, f a, .mk a, Category.id_comp _⟩, hf a, ha⟩

/-- A map from a chart to the extension of scalars of a scheme over `k` commutes with a power of the
Frobenius automorphism. -/
theorem exists_comp_extendFrobenius_eq {P : Chart S F} (f : P ⟶ q.extend F m) (M : P.Model) :
    ∃ d > 0, ∀ n : ℕ, d ∣ n → ∀ i : ℤ, ∃ ψ : P ⟶ P, (Chart.toAffine S F).map ψ ≫ M.hom = M.hom ∧
      f ≫ extendFrobenius F m q (i * n) = ψ ≫ f := by
  obtain ⟨M', b, e, hb, he⟩ := Chart.Model.exists_common M.hom
    ((Chart.toAffine S F).map f ≫ extendProj m q)
  refine ⟨Module.finrank k M'.field, Module.finrank_pos, fun _ ⟨d, hd⟩ i ↦ ?_⟩
  obtain ⟨ψ, hψ, hψ'⟩ := M'.exists_frobenius (i * d)
  refine ⟨ψ, by rw [← hb, ← Category.assoc, hψ'], extend_hom_ext ?_ ?_⟩
  · rw [Chart.power_comp, Chart.power_comp, hψ, power_extendFrobenius, hd]
    push_cast
    ring
  · rw [Functor.map_comp, Category.assoc, extendFrobenius_comp_proj, Functor.map_comp,
      Category.assoc, ← he, ← Category.assoc, hψ']

/-- An étale covering of the extension of scalars of a scheme over `k` has a refinement that stays
in it under the powers of the Frobenius automorphism. -/
theorem exists_forall_comp_extendFrobenius {T : Sieve (q.extend F m)}
    (hT : T ∈ etaleTopology S F (q.extend F m)) : ∃ T' ∈ etaleTopology S F (q.extend F m),
      ∀ (P : Chart S F) (f : P ⟶ q.extend F m), T' f →
        ∀ i : ℤ, T (f ≫ extendFrobenius F m q i) := by
  obtain ⟨ι, _, P, f, hf, hf', hcov⟩ := exists_finite_etale_cover hT
  have := Fintype.ofFinite ι
  choose d hd h using fun a ↦ exists_comp_extendFrobenius_eq (f a) (Chart.nonempty_model (P a)).some
  let n := ∏ a, d a
  have hn : 0 < n := Finset.prod_pos fun a _ ↦ hd a
  let T₁ (i : ℕ) := (Sieve.generate (.ofArrows P f)).pullback (extendFrobenius F m q i)
  refine ⟨(Finset.range n).inf T₁, Finset.inf_induction ((etaleTopology S F).top_mem _)
      (fun _ h _ h' ↦ (etaleTopology S F).intersection_covering h h')
        fun i _ ↦ (etaleTopology S F).pullback_stable _ (generate_ofArrows_mem hf' hcov),
          fun Q g hg i ↦ ?_⟩
  have hj : 0 ≤ i % n := i.emod_nonneg (by exact_mod_cast hn.ne')
  have hj' : (i % n).toNat < n := by
    have := i.emod_lt_of_pos (b := n) (by exact_mod_cast hn)
    omega
  have h₂ : (Finset.range n).inf T₁ ≤ T₁ (i % n).toNat := Finset.inf_le (Finset.mem_range.2 hj')
  obtain ⟨_, u, _, ⟨a⟩, hu⟩ := h₂ g hg
  obtain ⟨ψ, -, hψ⟩ := h a n (Finset.dvd_prod_of_mem _ (Finset.mem_univ a)) (i / n)
  have e : g ≫ extendFrobenius F m q i = u ≫ ψ ≫ f a := by
    rw [← hψ, ← Category.assoc, hu, Category.assoc]
    congr 1
    refine extend_hom_ext ?_ (by simp)
    rw [Chart.power_comp, power_extendFrobenius, power_extendFrobenius, power_extendFrobenius,
      Int.toNat_of_nonneg hj, add_comm, i.ediv_mul_add_emod]
  rw [e, ← Category.assoc]
  exact T.downward_closed (hf a) _

/-- The maps of schemes over `k` after which a section of `W` lifts to `V`. -/
def liftSieve {V W : WeilSheaf S F R} (g : V ⟶ W) (s : W.obj.obj (op (q.extend F m))) :
    Sieve q where
  arrows r e := ∃ t : V.obj.obj (op (r.extend F m)),
    g.hom.app _ t = W.obj.map (extendMap F m e).op s
  downward_closed := by
    rintro r r' e ⟨t, ht⟩ e'
    refine ⟨V.obj.map (extendMap F m e').op t, ?_⟩
    rw [extendMap_comp, op_comp, W.obj.map_comp, ModuleCat.comp_apply, ← ht]
    exact congr($(g.hom.naturality (extendMap F m e').op) t)

/-- A section of a quotient of a Weil sheaf over the extension of scalars of a scheme over `k` lifts
locally over `k`. -/
theorem liftSieve_mem {V W : WeilSheaf S F R} (g : V ⟶ W) [Epi g]
    (s : W.obj.obj (op (q.extend F m))) : liftSieve g s ∈ lisseEtaleTopology S k q := by
  have : (etaleTopology S F).WEqualsLocallyBijective (ModuleCat.{0} R) :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
  have : Sheaf.IsLocallySurjective g := (Sheaf.isLocallySurjective_iff_epi' _ g).2 inferInstance
  obtain ⟨T, hT, h⟩ := exists_forall_comp_extendFrobenius
    (Presheaf.imageSieve_mem (etaleTopology S F) g.hom s)
  refine mem_lisseEtaleTopology_of_models hT fun P f hf hf' ↦ ?_
  obtain rfl : P.level = m := hf'.level_eq
  obtain ⟨M, e, -, he, -⟩ := Chart.Model.exists_common
    ((Chart.toAffine S F).map f ≫ extendProj _ q) ((Chart.toAffine S F).map f ≫ extendProj _ q)
  choose t ht using h P f hf
  obtain ⟨y, hy⟩ := (M.bijective_map_extendHom V).2 fun i ↦ t i
  refine ⟨M, e, he.symm, y, (M.bijective_map_extendHom W).1 (funext fun i ↦ ?_)⟩
  have h₁ : extendHom M.hom i le_rfl ≫ extendMap F P.level e =
      f ≫ extendFrobenius F P.level q i := by
    refine extend_hom_ext ?_ (by simp [he])
    rw [Chart.power_comp, Chart.power_comp, hf'.power_eq, power_extendHom, power_extendMap,
      power_extendFrobenius, zero_add, add_zero]
  calc
    W.obj.map (extendHom M.hom i le_rfl).op (g.hom.app _ y) =
        g.hom.app _ (V.obj.map (extendHom M.hom i le_rfl).op y) :=
      congr($(g.hom.naturality (extendHom M.hom i le_rfl).op) y).symm
    _ = W.obj.map (f ≫ extendFrobenius F P.level q i).op s :=
      (congrArg (g.hom.app _) (congrFun hy i)).trans (ht i)
    _ = W.obj.map (extendHom M.hom i le_rfl).op (W.obj.map (extendMap F P.level e).op s) := by
      rw [← h₁, op_comp, W.obj.map_comp, ModuleCat.comp_apply]

end WebsterWilliamson.QuotientStack
