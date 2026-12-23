import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.Sections
import Canon.Lemmas.StatementNotions.EtaleCohomology.GysinExt
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.EtaleCovers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocallyExact

/-!
# Covers by one étale chart

Finitely many étale charts over a chart `p` have a disjoint union, which is one étale chart over
`p`. So sections of a quotient of sheaves lift to covers by one chart, and the free sheaves of the
charts are generators with this property.

## Main results

* `WebsterWilliamson.QuotientStack.exists_disjointUnion`: sections on a disjoint union.
* `WebsterWilliamson.QuotientStack.exists_singleton_app_eq`: sections lift to covers by one chart.
* `WebsterWilliamson.QuotientStack.liftsLocally_freeYoneda` and
  `WebsterWilliamson.QuotientStack.isSeparating_freeYoneda`: the same for maps of the free sheaves.
-/

open CategoryTheory StatementNotions.EtaleCohomology Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

namespace Chart

variable {p q r : Chart S F}

/-- A morphism to the target of an étale morphism lifts to its source if its map of functions
extends. -/
theorem IsEtale.exists_comp_eq {f : q ⟶ p} (hf : IsEtale f) (g : r ⟶ p) (c : q.ring →ₐ[k] r.ring)
    (hc : c.comp f.algHom = g.algHom) : ∃ h : r ⟶ q, h ≫ f = g ∧ h.algHom = c := by
  refine ⟨.mk c g.power (fun x => ?_) ((mapGroup c f.translation)⁻¹ * g.translation) ?_
    (g.level_le.trans_eq hf.level_eq.symm), Hom.ext hc ?_ (mul_inv_cancel_left _ _), rfl⟩
  · have h := f.algHom_frobenius ((frobenius k F ^ g.power) x)
    rw [hf.power_eq, zpow_zero, AlgEquiv.one_apply] at h
    rw [← h, ← AlgHom.comp_apply, hc, g.algHom_frobenius]
  · rw [mul_smul, g.translation_smul, ← hc, mapPoint_comp, ← f.translation_smul, mapPoint_smul,
      inv_smul_smul]
  · exact (congrArg (g.power + ·) hf.power_eq).trans (add_zero _)

/-- A morphism between étale charts over `p` is étale. -/
theorem IsEtale.of_comp {f : q ⟶ p} (hf : IsEtale f) {g : r ⟶ q} (hg : IsEtale (g ≫ f)) :
    IsEtale g := by
  refine ⟨?_, hg.level_eq.trans hf.level_eq.symm, ?_⟩
  · have := hg.power_eq
    rwa [power_comp, hf.power_eq, add_zero] at this
  · let : Algebra p.ring q.ring := f.algHom.toRingHom.toAlgebra
    let : Algebra q.ring r.ring := g.algHom.toRingHom.toAlgebra
    let : Algebra p.ring r.ring := (g ≫ f).algHom.toRingHom.toAlgebra
    have : IsScalarTower p.ring q.ring r.ring := .of_algebraMap_eq fun _ => rfl
    have : Algebra.Etale p.ring q.ring := hf.etale
    have : Algebra.Etale p.ring r.ring := hg.etale
    exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_restrictScalars p.ring q.ring r.ring)

/-- A morphism that is onto on functions is a monomorphism. -/
theorem mono_of_surjective {f : q ⟶ p} (hf : Function.Surjective f.algHom) : Mono f where
  right_cancellation {r} a b h := by
    have h₁ : a.algHom = b.algHom := AlgHom.ext fun x => by
      obtain ⟨x, rfl⟩ := hf x
      exact congr(($h).algHom x)
    have h₂ : a.power + f.power = b.power + f.power := congrArg Hom.power h
    have h₃ : mapGroup a.algHom f.translation * a.translation =
      mapGroup b.algHom f.translation * b.translation := congrArg Hom.translation h
    rw [h₁] at h₃
    exact Hom.ext h₁ (add_right_cancel h₂) (mul_left_cancel h₃)

end Chart

variable {R : Type} [Ring R] {X Y : Sheaf (etaleTopology S F) (ModuleCat.{0} R)}

/-- A sheaf has no sections other than zero on a chart without points. -/
theorem subsingleton_section (X : Sheaf (etaleTopology S F) (ModuleCat.{0} R)) {p : Chart S F}
    [Subsingleton p.ring] : Subsingleton (X.obj.obj (op p)) :=
  ⟨fun _ _ => section_ext X (T := ⊥) (fun P => (IsEmpty.false P).elim) fun _ _ h => h.elim⟩

attribute [local instance] hasSheafCompose_forget in
/-- Sections on finitely many étale charts over `p` are a section on one étale chart, the disjoint
union. -/
theorem exists_disjointUnion {p : Chart S F} {ι : Type} [Finite ι] {q : ι → Chart S F}
    {f : ∀ i, q i ⟶ p} (hf : ∀ i, Chart.IsEtale (f i)) (x : ∀ i, X.obj.obj (op (q i))) :
    ∃ (r : Chart S F) (g : r ⟶ p) (j : ∀ i, q i ⟶ r), Chart.IsEtale g ∧ (∀ i, j i ≫ g = f i) ∧
      Sieve.generate (Presieve.ofArrows _ j) ∈ etaleTopology S F r ∧
        ∃ y, ∀ i, X.obj.map (j i).op y = x i := by
  classical
  let (i : ι) : Algebra p.ring (q i).ring := (f i).algHom.toRingHom.toAlgebra
  have (i : ι) : Algebra.Etale p.ring (q i).ring := (hf i).etale
  let r := p.ofEtale (∀ i, (q i).ring)
  let g : r ⟶ p := p.ofEtaleMap (∀ i, (q i).ring)
  have hg : Chart.IsEtale g := p.isEtale_ofEtaleMap _
  let c (i : ι) : r.ring →ₐ[k] (q i).ring :=
    ⟨Pi.evalRingHom (fun i => (q i).ring) i, fun a => (f i).algHom.commutes a⟩
  choose j hj hj' using fun i => hg.exists_comp_eq (f i) (c i) (AlgHom.ext fun a => rfl)
  have hjm (i : ι) : Mono (j i) := Chart.mono_of_surjective fun a => by
    obtain ⟨b, hb⟩ := Function.surjective_eval (β := fun i => (q i).ring) i a
    exact ⟨b, by rw [hj']; exact hb⟩
  have hcov : Sieve.generate (Presieve.ofArrows _ j) ∈ etaleTopology S F r := fun P => by
    obtain ⟨i, Q, hQ⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq (R := fun i => (q i).ring) P
    refine ⟨q i, j i, ⟨_, 𝟙 _, _, .mk i, Category.id_comp _⟩,
      hg.of_comp (by rw [hj]; exact hf i), Q, ?_⟩
    rw [hj']
    exact hQ
  refine ⟨r, g, j, hg, hj, hcov, ?_⟩
  have hX := (isSheaf_iff_isSheaf_of_type _ _).1 (GrothendieckTopology.HasSheafCompose.isSheaf
    (F := forget (ModuleCat.{0} R)) X.obj X.property)
  have hX' := (Presieve.isSheafFor_iff_generate _).2 (hX _ hcov)
  refine ((Presieve.isSheafFor_arrows_iff _ _).1 hX' x fun i i' t a b hab => ?_).exists
  by_cases h : i = i'
  · subst h
    rw [(cancel_mono (j i)).1 hab]
  · have h' := congr(($hab).algHom (Pi.single (M := fun i => (q i).ring) i 1))
    rw [Chart.algHom_comp, Chart.algHom_comp, hj', hj'] at h'
    have h₁ : a.algHom (Pi.single (M := fun i => (q i).ring) i 1 i) =
      b.algHom (Pi.single (M := fun i => (q i).ring) i 1 i') := h'
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' h, map_one, map_zero] at h₁
    have : Subsingleton t.ring := subsingleton_of_zero_eq_one h₁.symm
    exact (subsingleton_section X).elim _ _

/-- A section of a quotient of sheaves lifts to one étale chart that covers `p`. -/
theorem exists_singleton_app_eq (e : X ⟶ Y) [Epi e] {p : Chart S F} (y : Y.obj.obj (op p)) :
    ∃ (q : Chart S F) (f : q ⟶ p) (x : X.obj.obj (op q)), Chart.IsEtale f ∧
      Sieve.generate (Presieve.singleton f) ∈ etaleTopology S F p ∧
        e.hom.app _ x = Y.obj.map f.op y := by
  obtain ⟨ι, _, q, f, hf, hcov, hy⟩ := exists_etale_app_eq e y
  choose x hx using hy
  obtain ⟨r, g, j, hg, hj, hr, x, hx'⟩ := exists_disjointUnion hf x
  refine ⟨r, g, x, hg, fun P => ?_, ?_⟩
  · obtain ⟨i, Q, hQ⟩ := hcov P
    refine ⟨r, g, ⟨_, 𝟙 _, _, ⟨⟩, Category.id_comp _⟩, hg,
      Q.comap (j i).algHom.toRingHom, Eq.trans ?_ hQ⟩
    rw [← hj i]
    rfl
  · refine eq_of_map_eq Y hr fun i => ?_
    rw [← NatTrans.naturality_apply, hx', hx, ← hj i, op_comp, Y.obj.map_comp]
    rfl

/-- Maps from the free sheaf of a chart lift along epimorphisms to the free sheaf of one étale
chart that covers it. -/
theorem liftsLocally_freeYoneda : LiftsLocally (ObjectProperty.ofObj fun p : Chart S F =>
    Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of R R)) := by
  rintro _ X Y ⟨p⟩ e _ y
  obtain ⟨q, f, x, -, hf, hx⟩ := exists_singleton_app_eq e (sectionEquiv y)
  refine ⟨_, freeYonedaMap f, sectionEquiv.symm x, ⟨q⟩, epi_freeYonedaMap hf,
    sectionEquiv.injective ?_⟩
  rw [sectionEquiv_comp, AddEquiv.apply_symm_apply, hx, sectionEquiv_freeYonedaMap_comp]

/-- The free sheaves of the charts are generators. -/
theorem isSeparating_freeYoneda : (ObjectProperty.ofObj fun p : Chart S F =>
    Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of R R)).IsSeparating := fun X Y f g h => by
  ext p x
  have := congrArg sectionEquiv (h _ ⟨p.unop⟩ (sectionEquiv.symm x))
  rwa [sectionEquiv_comp, sectionEquiv_comp, AddEquiv.apply_symm_apply] at this

end WebsterWilliamson.QuotientStack
