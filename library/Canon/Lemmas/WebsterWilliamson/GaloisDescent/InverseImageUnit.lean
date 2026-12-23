import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Local
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.ChartImage
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.ModelSections

/-!
# The fixed sections of an inverse image

Let `K` be a projective system of sheaves on the schemes over a quotient stack over a finite field.
The sections of the inverse image of `K` that the Frobenius automorphism fixes are the sections
of `K`.

## Main result

* `WebsterWilliamson.QuotientStack.isIso_toWeilSheafAdjunction_unit`
-/

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

open LisseEtale chartImage invariants Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {m : ℕ} {q : LisseEtale S k}

theorem comap_extendProj_surjective (m : ℕ) (q : LisseEtale S k) :
    Function.Surjective (PrimeSpectrum.comap (extendProj (F := F) m q).algHom.toRingHom) := by
  intro y
  let x : PrimeSpectrum F := ⊥
  obtain ⟨T, -, hT⟩ := exists_primeSpectrum_tensorProduct (R := k) x y (Subsingleton.elim _ _)
  exact ⟨T, hT⟩

/-- If every étale map in a covering of the extension of scalars of a scheme has a model in a sieve,
then the sieve is a covering. -/
theorem mem_lisseEtaleTopology_of_models {T : Sieve (q.extend F m)}
    (hT : T ∈ etaleTopology S F (q.extend F m)) {T' : Sieve q}
    (h : ∀ (P : Chart S F) (f : P ⟶ q.extend F m), T f → Chart.IsEtale f →
      ∃ (M : P.Model) (e : M.scheme ⟶ q), (Chart.toAffine S F).map f ≫ extendProj m q =
        M.hom ≫ (toAffine S k).map e ∧ T' e) : T' ∈ lisseEtaleTopology S k q := fun y ↦ by
  obtain ⟨x, rfl⟩ := comap_extendProj_surjective (F := F) m q y
  obtain ⟨P, f, hf, hf', z, rfl⟩ := hT x
  obtain ⟨M, e, he, hT'⟩ := h P f hf hf'
  exact ⟨M.scheme, e, hT', M.isEtale hf' he, z.comap M.hom.algHom.toRingHom,
    congr(PrimeSpectrum.comap ($he).algHom.toRingHom z).symm⟩

variable [S.IsAlgebraic] (K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R))

theorem toWeilSheafAdjunction_unit_app : (toWeilSheafAdjunction S F R).unit.app K =
    toFixedSections (toSheafify (etaleTopology S F) (chartImage F (K ⋙ sheafToPresheaf _ _))) :=
  congrArg toFixedSections ((sheafificationAdjunction _ _).homEquiv_id _)

variable (F) in
theorem injective_fix_toSheafify : Function.Injective (fix (toSheafify (etaleTopology S F)
    (chartImage F (K ⋙ sheafToPresheaf _ _))) m q) := by
  refine (injective_iff_map_eq_zero _).2 fun (s : (K.obj (op m)).obj.obj (op q)) hs ↦ ?_
  let C := chartImage F (K ⋙ sheafToPresheaf _ _)
  let η := toSheafify (etaleTopology S F) C
  let c : C.obj (op (q.extend F m)) := chartImage.mk _ (extendProj m q) (level_extend_le F m q) s
  have h : η.app _ c = η.app _ 0 := (congrArg Subtype.val hs).trans (map_zero _).symm
  refine section_ext (K.obj (op m)) (T := ⟨fun r e ↦ (K.obj (op m)).obj.map e.op s = 0, ?_⟩)
    (mem_lisseEtaleTopology_of_models (Presheaf.equalizerSieve_mem _ η _ _ h)
      fun P f hf hf' ↦ ?_) fun r e he ↦ he.trans (map_zero _).symm
  · intro r r' e he g
    exact (congr($((K.obj (op m)).obj.map_comp e.op g.op) s)).trans
      ((congrArg ((K.obj (op m)).obj.map g.op) he).trans (map_zero _))
  · have hf₀ : C.map f.op c = 0 := hf.trans (map_zero _)
    obtain ⟨M, e, he, h⟩ := chartImage.exists_map_eq_zero (K := K ⋙ sheafToPresheaf _ _)
      hf'.level_eq ((map_mk f (extendProj m q) (level_extend_le F m q) s).symm.trans hf₀)
    exact ⟨M, e, he.symm, h⟩

variable (F) in
theorem surjective_fix_toSheafify : Function.Surjective (fix (toSheafify (etaleTopology S F)
    (chartImage F (K ⋙ sheafToPresheaf _ _))) m q) := by
  let C := chartImage F (K ⋙ sheafToPresheaf _ _)
  let V : WeilSheaf S F R := (presheafToSheaf (etaleTopology S F) _).obj C
  let η : C ⟶ V.obj := toSheafify (etaleTopology S F) C
  intro (v : invariants V.obj m q)
  refine exists_app_eq_of_locally ((toFixedSections (K := K) (W := V) η).app (op m))
    (fun r _ ↦ injective_fix_toSheafify F K) v
      (mem_lisseEtaleTopology_of_models (Presheaf.imageSieve_mem _ η v.1) fun P f hf hf' ↦ ?_)
  obtain ⟨c, hc⟩ := hf
  have hm : P.level = m := hf'.level_eq
  obtain ⟨M₀, s, rfl⟩ := chartImage.exists_mk_eq (K := K ⋙ sheafToPresheaf _ _) hm c
  obtain ⟨M, e₀, e, h₀, h⟩ := Chart.Model.exists_common M₀.hom
    ((Chart.toAffine S F).map f ≫ extendProj m q)
  let t : (K.obj (op m)).obj.obj (op M.scheme) := (K.obj (op m)).obj.map e₀.op s
  refine ⟨M, e, h.symm, t, M.ext_of_pull (V := V) hm (s := fix η m M.scheme t)
    (t := invariants.map V.obj e (le_refl m) v) ?_⟩
  rw [pull_fix, pull_map, h, pull_eq]
  refine Eq.trans (congrArg (η.app (op P)) ?_) hc
  exact (mk_map (K := K ⋙ sheafToPresheaf _ _) M.hom _ e₀ s).trans (by rw [h₀])

/-- The fixed sections of the inverse image of a system are the system. -/
instance isIso_toWeilSheafAdjunction_unit : IsIso (toWeilSheafAdjunction S F R).unit := by
  have h (K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)) (m : ℕᵒᵖ) :
      IsIso (((toWeilSheafAdjunction S F R).unit.app K).app m) := by
    have h (q : (LisseEtale S k)ᵒᵖ) :
        IsIso ((((toWeilSheafAdjunction S F R).unit.app K).app m).hom.app q) := by
      rw [ConcreteCategory.isIso_iff_bijective, toWeilSheafAdjunction_unit_app]
      exact ⟨injective_fix_toSheafify F K, surjective_fix_toSheafify F K⟩
    have : IsIso ((sheafToPresheaf _ _).map (((toWeilSheafAdjunction S F R).unit.app K).app m)) :=
      @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ h
    exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  have (K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)) :
      IsIso ((toWeilSheafAdjunction S F R).unit.app K) :=
    NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

instance : (toWeilSheaf S F R).Full :=
  (toWeilSheafAdjunction S F R).fullyFaithfulLOfIsIsoUnit.full

instance : (toWeilSheaf S F R).Faithful :=
  (toWeilSheafAdjunction S F R).fullyFaithfulLOfIsIsoUnit.faithful

end WebsterWilliamson.QuotientStack
