/-
Horns of the coherent nerve of splittings over the families of their sources and of their targets.
-/
import Canon.Lemmas.InfinityCat.CoherentJointLift
import Canon.Lemmas.Topology.Conical.Splitting.Squares

/-!
# Horns of splittings over sources and targets

Over families with identities as maps of indices, a square between two splittings is the same as
a simplex between the sources, and as a simplex between the targets which respects the pieces
with simplices between the discarded members.  So horns of the coherent nerve of splittings with
a missing face other than the first fill over such simplices of sources, and over such simplices
of targets and discarded members.

## Main definitions and results

* `Topology.SnglrFam.IsDiag`: simplices of morphisms over the identity of the index set.
* `Topology.SnglrFam.Splitting.partFunctor`: a member as a one-member family.
* `Topology.SnglrFam.Splitting.exists_horn_fill_src`,
  `Topology.SnglrFam.Splitting.exists_horn_fill_tgt`.
* `Topology.SnglrFam.Splitting.exists_edge_lift_src`.
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Set MonoidalCategory

noncomputable section

namespace Topology.SnglrFam

/-- A simplex of morphisms between families of one length over the identity of the index set. -/
def IsDiag {X Y : SnglrFam} {d : SimplexCategoryᵒᵖ} (p : (sHom X Y).obj d) : Prop :=
  ∃ h : X.card = Y.card, ∀ i, HomSimplex.index p i = some (Fin.cast h i)

/-- Between families with given members it is lying over the identity. -/
theorem IsDiag.index_eq {m : ℕ} {M N : Fin m → _} {d : SimplexCategoryᵒᵖ}
    {p : (sHom (ofFn M) (ofFn N)).obj d} (h : IsDiag p) :
    HomSimplex.index p = some := by
  obtain ⟨e, he⟩ := h
  exact funext fun i => (he i).trans (congrArg some (Fin.ext rfl))

namespace Splitting

variable {n l : ℕ} {α : Fin n → Option (Fin l)}

variable (α) in
/-- A member of the sources as a family with one member. -/
def partFunctor (i : Fin n) : EnrichedFunctor SSet.{0} (Splitting α) SnglrFam where
  obj s := ofFn fun _ : Fin 1 => s.src i
  map s t :=
    { app := fun d => ↾fun p => diagSimplex fun _ => diagMap p.1.1 p.2.1 i
      naturality := fun _ _ _ => by
        refine ConcreteCategory.hom_ext _ _ fun p => ?_
        exact diag_ext rfl rfl fun _ _ => rfl }
  map_id s := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
    exact diag_ext rfl rfl fun _ _ => rfl
  map_comp s t u := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_
    refine diag_ext rfl (index_sComp_diag rfl rfl) fun _ z => ?_
    obtain ⟨x, y⟩ := z
    refine (diagMap_sComp p.1.2.1 p.2.2.1 i x y).trans ?_
    exact (diagMap_sComp (g := diagSimplex fun _ => diagMap p.1.1.1 p.1.2.1 i)
      (g' := diagSimplex fun _ => diagMap p.2.1.1 p.2.2.1 i) rfl rfl (0 : Fin 1) x y).symm

variable (α) in
/-- The targets and the discarded members, as simplicial functors. -/
def outFunctor : Option {i : Fin n // α i = none} →
    EnrichedFunctor SSet.{0} (Splitting α) SnglrFam :=
  fun a => a.elim (tgtFunctor α) fun i => partFunctor α i.1

/-- Every simplex between the sources over the identity lifts. -/
theorem lifts_src (hcop : HasCopairs) (hfac : HasFactors) {s s' : Splitting α}
    {d : SimplexCategoryᵒᵖ}
    (g : Unit → (sHom ((srcFunctor α).obj s) ((srcFunctor α).obj s')).obj d)
    (hg : ∀ u, IsDiag (g u)) : CoherentNerve.Lifts (fun _ : Unit => srcFunctor α) g :=
  ⟨⟨(g (), _), (exists_isSquare_of_src hcop hfac (g ())
    (IsDiag.index_eq (hg ()))).choose_spec⟩, fun _ => rfl⟩

/-- A horn of dimension at least two with a missing face other than the first fills over a
simplex of families over the identity, read at the sources. -/
theorem exists_horn_fill_src (hcop : HasCopairs) (hfac : HasFactors) {m : ℕ} {k : Fin (m + 3)}
    (hk : 0 < k) (σ₀ : (Λ[m + 2, k] : SSet.{1}) ⟶ SimplicialNerve (Splitting α))
    (τ : (Δ[m + 2] : SSet.{1}) ⟶ SimplicialNerve SnglrFam)
    (hτ : σ₀ ≫ CoherentNerve.mapOfEnriched (srcFunctor α) = Λ[m + 2, k].ι ≫ τ)
    (hQ : ∀ (i j : ULift.{0} (Fin (m + 3))) (d : SimplexCategoryᵒᵖ)
      (s : (CoherentNerve.Chains i j).obj d),
      IsDiag ((EnrichedFunctor.map (SSet.yonedaEquiv τ :
        EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (m + 3)))) SnglrFam)
          ⟨i⟩ ⟨j⟩).app d s)) :
    ∃ σ : Δ[m + 2] ⟶ SimplicialNerve (Splitting α),
      Λ[m + 2, k].ι ≫ σ = σ₀ ∧ σ ≫ CoherentNerve.mapOfEnriched (srcFunctor α) = τ := by
  obtain ⟨σ, h₁, h₂⟩ := CoherentNerve.exists_horn_fill_of_lifts
    (G := fun _ : Unit => srcFunctor α) hk (fun _ _ _ p q h => Square.ext_src (h ()))
    (fun _ _ _ _ p => IsDiag p) (fun _ _ _ _ _ g hg _ => lifts_src hcop hfac g hg)
    (fun _ _ _ _ g _ hg _ _ _ => lifts_src hcop hfac g hg) σ₀ (fun _ => τ) (fun _ => hτ)
    (fun _ => hQ)
  exact ⟨σ, h₁, h₂ ()⟩

/-- A family of simplices between the targets and the discarded members over the identities
lifts exactly when that between the targets respects the pieces. -/
theorem lifts_out_iff (hfac : HasFactors) {s s' : Splitting α} {d : SimplexCategoryᵒᵖ}
    (g : ∀ a, (sHom ((outFunctor α a).obj s) ((outFunctor α a).obj s')).obj d)
    (hg : ∀ a, IsDiag (g a)) :
    CoherentNerve.Lifts (outFunctor α) g ↔
      Respects s s' (g none) (IsDiag.index_eq (hg none)) := by
  constructor
  · rintro ⟨p, hp⟩
    intro t i j e x
    have := Square.respects p t i j e x
    rwa [show diagMap p.1.2 p.2.2.1 j = diagMap (g none) (IsDiag.index_eq (hg none)) j from
      map_simplex_congr (hp none) _ _] at this
  · intro hr
    obtain ⟨h, hh, hs, hf⟩ := exists_isSquare_of_tgt hfac hr fun i hi =>
      diagMap (g (some ⟨i, hi⟩)) (IsDiag.index_eq (hg (some ⟨i, hi⟩))) (0 : Fin 1)
    refine ⟨⟨(h, g none), hs⟩, fun a => ?_⟩
    rcases a with _ | ⟨i, hi⟩
    · rfl
    refine diag_ext rfl (IsDiag.index_eq (hg (some ⟨i, hi⟩))) fun z w => ?_
    obtain rfl : z = (0 : Fin 1) := Subsingleton.elim _ _
    exact congrArg (fun f => f.1 w) (hf i hi)

/-- A horn of dimension at least two with a missing face other than the first fills over
simplices of families over the identities, read at the targets and at the discarded members. -/
theorem exists_horn_fill_tgt (hfac : HasFactors) {m : ℕ} {k : Fin (m + 3)} (hk : 0 < k)
    (σ₀ : (Λ[m + 2, k] : SSet.{1}) ⟶ SimplicialNerve (Splitting α))
    (τ : Option {i : Fin n // α i = none} →
      ((Δ[m + 2] : SSet.{1}) ⟶ SimplicialNerve SnglrFam))
    (hτ : ∀ a, σ₀ ≫ CoherentNerve.mapOfEnriched (outFunctor α a) = Λ[m + 2, k].ι ≫ τ a)
    (hQ : ∀ a (i j : ULift.{0} (Fin (m + 3))) (d : SimplexCategoryᵒᵖ)
      (s : (CoherentNerve.Chains i j).obj d),
      IsDiag ((EnrichedFunctor.map (SSet.yonedaEquiv (τ a) :
        EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (m + 3)))) SnglrFam)
          ⟨i⟩ ⟨j⟩).app d s)) :
    ∃ σ : Δ[m + 2] ⟶ SimplicialNerve (Splitting α),
      Λ[m + 2, k].ι ≫ σ = σ₀ ∧
        ∀ a, σ ≫ CoherentNerve.mapOfEnriched (outFunctor α a) = τ a := by
  refine CoherentNerve.exists_horn_fill_of_lifts (G := outFunctor α) hk
    (fun s s' d p q h => Square.ext_tgt (h none) fun i hi => ?_)
    (fun _ _ _ _ p => IsDiag p) (fun s s' d d' θ g hg h => ?_)
    (fun s s' s'' d g g' hg hg' h' h => ?_) σ₀ τ hτ hQ
  · exact map_simplex_congr (h (some ⟨i, hi⟩)) (i := (0 : Fin 1)) (l := (0 : Fin 1)) rfl rfl
  · have hg' : ∀ a, IsDiag ((sHom ((outFunctor α a).obj s) ((outFunctor α a).obj s')).map θ (g a)) :=
      fun a => (hg a).imp fun _ e => e
    exact (lifts_out_iff hfac g hg).2
      ((respects_map_iff θ (IsDiag.index_eq (hg none))).1 ((lifts_out_iff hfac _ hg').1 h))
  · have hgg : ∀ a, IsDiag (CoherentNerve.sComp (g a) (g' a)) := fun a => by
      obtain ⟨e, he⟩ := hg a
      obtain ⟨e', he'⟩ := hg' a
      exact ⟨e.trans e', fun i => by rw [index_sComp, he, Option.bind_some, he']; rfl⟩
    exact (lifts_out_iff hfac g hg).2
      (((lifts_out_iff hfac g' hg').1 h').of_sComp ((lifts_out_iff hfac _ hgg).1 h))

/-- A morphism over the identity into the source of a splitting lifts to a morphism of
splittings into it, its splitting having the disjoint unions as targets. -/
theorem exists_edge_lift_src (hcop : HasCopairs) (hfac : HasFactors) (s : Splitting α)
    {X : SnglrFam} (g : X ⟶ s.srcFam) (hg : IsDiag (d := op ⦋0⦌) g) :
    ∃ σ : (SimplicialNerve (Splitting α)) _⦋1⦌,
      (SimplicialNerve (Splitting α)).δ 0 σ =
          (CoherentNerve.ofNerve (Splitting α)).app (op ⦋0⦌) (nerveEquiv.symm s) ∧
        (CoherentNerve.mapOfEnriched (srcFunctor α)).app _ σ =
          (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
  obtain ⟨m, M⟩ := X
  obtain rfl : m = n := hg.1
  let t : Splitting α :=
    { src := M
      tgt := (push (ofFn M) α).2
      hom := pushHom (ofFn M) α
      index_hom := rfl
      exists_eq := fun j y => ⟨y.1.1, y.1.2, y.2, rfl⟩ }
  obtain ⟨k, hk⟩ := exists_isSquare_of_src (s := t) (s' := s) hcop hfac g (IsDiag.index_eq hg)
  obtain ⟨σ, h₀, h₁⟩ := CoherentNerve.exists_edge_lift_of_lifts
    (G := fun _ : Unit => srcFunctor α) s (fun _ => g) ⟨t, ⟨(g, k), hk⟩, fun _ => Sigma.ext rfl
        (heq_of_eq ((CoherentNerve.underlying_map _ _).trans ((homEquiv' _ _).symm_apply_eq.2
          ((congrArg (fun p => ((srcFunctor α).map t s).app (op ⦋0⦌) p)
            ((SSet.unitHomEquiv _).apply_symm_apply _)).trans
              ((SSet.unitHomEquiv _).apply_symm_apply _).symm))))⟩
  exact ⟨σ, h₀, h₁ ()⟩

end Splitting

end Topology.SnglrFam
