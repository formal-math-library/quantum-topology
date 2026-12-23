import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.ScanTower
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.Structured
import Canon.Published5.ManifoldSpectrum

/-!
# Stabilised and translated manifolds as members

The member of a closed manifold with a `θ`-structure is stabilised and translated with the manifold.

## Main results

* `Links5.SubmanifoldSpace.toMember_eq`: a criterion for the member of a manifold.
* `Links5.SubmanifoldSpace.toMember_stabilise`, `Links5.SubmanifoldSpace.toMember_translate`
-/

open Published5 CobordismProgram CobordismProgram.Submanifolds CobordismProgram.Theta

noncomputable section

namespace Links5.SubmanifoldSpace

variable {d N : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- A member with the points of a closed manifold and with values that carry the vectors of the
structure back to the tangent vectors is the member of that manifold. -/
theorem toMember_eq {M : ThetaSpace N θ} {μ : Member (thetaKind θ (EuclideanSpace ℝ (Fin N)))}
    (hcar : carrier μ = M.manifold.1)
    (hμ : ∀ e (y : X × (ℕ → EuclideanSpace ℝ (Fin N))), μ e = some y →
      (∀ m, columnsMap y.2 (projColumn (θ y.1) m) = y.2 m) ∧
        ∀ q : tangentVectors M.manifold.1, q.1.1 = e → (M.toFun q).proj = y.1 ∧
          columnsMap y.2 (TangentialFibre.vec (M.toFun q).snd) = q.1.2) : toMember M = μ := by
  funext e
  by_cases he : e ∈ M.manifold.1
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hcar.ge he : (μ e).isSome)
    have he' : (e, M) ∈ familyGraph (toMember : ThetaSpace N θ → _) := (carrier_toMember M).ge he
    have hy' := some_fieldValue _ ⟨_, he'⟩
    have ha := isFamily_toMember.isAdmissible ⟨_, he'⟩
    set y' := fieldValue (toMember : ThetaSpace N θ → _) ⟨_, he'⟩
    obtain ⟨hcol, hq⟩ := hμ e y hy
    have h1 : y'.1 = y.1 :=
      (columnsMap_toMember (q := ⟨(e, 0), he, zero_mem _⟩) hy'.symm).1.symm.trans
        (hq ⟨(e, 0), he, zero_mem _⟩ rfl).1
    refine hy'.symm.trans ((congrArg some (Prod.ext h1 (funext fun m => ?_))).trans hy.symm)
    have hm : y'.2 m ∈ HigherBord.tangentSpace M.manifold.1 e := by
      rw [← tangentSpan_eq_tangentSpace M.manifold.2.2.2 he, ← carrier_toMember M]
      exact ha.mem m
    let q : tangentVectors M.manifold.1 := ⟨(e, y'.2 m), he, hm⟩
    obtain ⟨h2, h3⟩ := columnsMap_toMember (q := q) hy'.symm
    have h4 : TangentialFibre.vec (M.toFun q).snd = projColumn (θ y'.1) m := by
      refine sub_eq_zero.1 (ha.2.2 _ (Submodule.sub_mem _ (h2 ▸ TangentialFibre.vec_mem _)
        (projColumn_spec _ m).1) ?_)
      rw [map_sub, sub_eq_zero]
      exact h3.trans (ha.1 m).symm
    rw [← hcol m, ← h1, ← h4]
    exact (hq q rfl).2.symm
  · exact (dif_neg he).trans (eq_none_of_notMem fun h => he (hcar.le h)).symm

/-- The value of a closed manifold at a point is admissible for the tangent space. -/
theorem isThetaValue_toMember {M : ThetaSpace N θ} {e : EuclideanSpace ℝ (Fin N)}
    {y : X × (ℕ → EuclideanSpace ℝ (Fin N))} (hy : toMember M e = some y) :
    IsThetaValue θ (HigherBord.tangentSpace M.manifold.1 e) y := by
  have he : e ∈ carrier (toMember M) := Option.isSome_iff_exists.2 ⟨y, hy⟩
  have ha := isFamily_toMember.isAdmissible ⟨(e, M), he⟩
  rw [show fieldValue toMember ⟨(e, M), he⟩ = y from
    Option.some_injective _ ((some_fieldValue _ _).trans hy)] at ha
  have h := carrier_toMember M
  rw [← tangentSpan_eq_tangentSpace M.manifold.2.2.2 (h ▸ he), ← h]
  exact ha

/-- Adding a last coordinate in the two ways is the same. -/
theorem inclSucc_eq_addLast : inclSucc N = addLast N :=
  ContinuousLinearMap.ext fun x => by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- Adding a last coordinate to a closed manifold adds it to its member. -/
theorem toMember_stabilise (M : ThetaSpace N θ) :
    toMember (Published5.stabilise (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d N M) =
      Stages.stabilise θ N (toMember M) := by
  refine toMember_eq ?_ fun e y hy => ?_
  · rw [Stages.stabilise, carrier_pushMember projSucc_inclSucc, carrier_toMember,
      inclSucc_eq_addLast]
    rfl
  · have he := mem_carrier_pushMember.1 (Option.isSome_iff_exists.2 ⟨y, hy⟩ :
      e ∈ carrier (Stages.stabilise θ N (toMember M)))
    obtain ⟨y₀, hy₀⟩ := Option.isSome_iff_exists.1 he.2
    have hy' := pushMember_apply_incl projSucc_inclSucc (j := Stages.stabValue θ N) (toMember M)
      (projSucc N e)
    rw [he.1, hy₀] at hy'
    obtain rfl : Stages.stabValue θ N y₀ = y := Option.some_injective _ (hy'.symm.trans hy)
    refine ⟨(Stages.isAdmissible_stabValue θ N _ y₀ (isThetaValue_toMember hy₀)).1, ?_⟩
    rintro q rfl
    obtain ⟨h1, -, h3⟩ := ManifoldSpace.mem_tangentVectors_of_push (dropLast_addLast N)
      M.manifold q.2
    obtain ⟨h4, h5⟩ := columnsMap_toMember (q := ⟨_, h1⟩) hy₀
    refine ⟨h4, (Finsupp.apply_linearCombination ℝ (inclSucc N).toLinearMap y₀.2 _).symm.trans ?_⟩
    rw [inclSucc_eq_addLast]
    exact (congrArg _ h5).trans h3

/-- The translate of a closed manifold has the translated member. -/
theorem toMember_translate (M : ThetaSpace N θ) (v : EuclideanSpace ℝ (Fin N)) :
    toMember (M.translate v) = translate v (toMember M) := by
  refine toMember_eq ?_ fun e y hy => ⟨(isThetaValue_toMember hy).1, ?_⟩
  · rw [carrier_translate, carrier_toMember]
    rfl
  · rintro q rfl
    exact columnsMap_toMember (M := M) (q := ⟨(q.1.1 - v, q.1.2), q.2.1,
      (tangentSpace_shift M.manifold.2.2.2 q.2.1).le q.2.2⟩) hy

/-- The empty manifold has the empty member. -/
theorem toMember_empty : toMember (ManifoldSpace.empty : ThetaSpace N θ) = emptyMember _ :=
  funext fun _ => dif_neg fun h => h

end Links5.SubmanifoldSpace
