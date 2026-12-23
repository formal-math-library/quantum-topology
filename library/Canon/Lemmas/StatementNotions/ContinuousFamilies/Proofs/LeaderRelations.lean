import Canon.Lemmas.FurtherNotions.AlexanderTrick
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Proofs.CollarComparison
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Proofs.GenericCollars
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Proofs.IsotopyExtension
import Canon.Lemmas.StatementNotions.PLFields.Maps
import Canon.Lemmas.StatementNotions.PLLocalRelations.Congruences

/-!
# A local relation for piecewise-linear maps that sees isotopy classes

Let finitely many piecewise-linear functions `g i` on a polyhedron `Q` be given.  Two maps `x` and
`y` to `Q` are equivalent if they agree on the boundary and, for almost all shifts `θ`, the sets
where a given `g i + θ i` is largest correspond under an isotopy of the source.

## Main definitions

* `PLBlob.leaderCongruence`: this equivalence relation is compatible with gluing.
-/

open Set Filter MeasureTheory PLTopology
open scoped Manifold

noncomputable section

namespace PLBlob

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : Set V} {ι : Type*}
  [Fintype ι] {g : ι → Q → ℝ}

/-- The boundary value of a map. -/
theorem plMaps_bd_apply {M : Manifold (n + 1)} (x : (plMaps (n + 1) Q).Field M) (b : M.boundary) :
    ((plMaps (n + 1) Q).bd x).1 b = x.1 (M.incl b) :=
  congrFun ((plMaps (n + 1) Q).restricts_bd x) b

theorem plMaps_bd_eq_iff {M : Manifold (n + 1)} {x y : (plMaps (n + 1) Q).Field M} :
    (plMaps (n + 1) Q).bd x = (plMaps (n + 1) Q).bd y ↔ ∀ m ∈ M.rim, x.1 m = y.1 m := by
  constructor
  · rintro h _ ⟨b, rfl⟩
    rw [← plMaps_bd_apply, ← plMaps_bd_apply, h]
  · exact fun h ↦ Subtype.ext (funext fun b ↦ by
      rw [plMaps_bd_apply, plMaps_bd_apply, h _ ⟨b, rfl⟩])

variable (g) in
/-- Maps are equivalent if they agree on the boundary and, for almost all shifts, the sets where a
given function is largest correspond under an isotopy. -/
def leaderSetoid (M : Manifold (n + 1)) : Setoid ((plMaps (n + 1) Q).Field M) where
  r x y := (plMaps (n + 1) Q).bd x = (plMaps (n + 1) Q).bd y ∧ ∀ᵐ θ : ι → ℝ, ∃ e : M.Homeo M,
    IsIsotopicToId e ∧ ∀ m, leaders g θ (y.1 (e m)) = leaders g θ (x.1 m)
  iseqv :=
    { refl x := ⟨rfl, .of_forall fun _ ↦ ⟨_, isIsotopicToId_refl M, fun _ ↦ rfl⟩⟩
      symm h := ⟨h.1.symm, h.2.mono fun θ ⟨e, he, hle⟩ ↦ ⟨_, he.symm, fun m ↦ by
        have := hle (e.symm m)
        rw [e.apply_symm_apply] at this
        exact this.symm⟩⟩
      trans h h' := ⟨h.1.trans h'.1, by
        filter_upwards [h.2, h'.2] with θ ⟨e, he, hle⟩ ⟨e', he', hle'⟩
        exact ⟨_, he.trans he', fun m ↦ (hle' _).trans (hle m)⟩⟩ }

/-- Extended isotopic maps on a ball are equivalent. -/
theorem leaderSetoid_of_isCollarImage (hg : ∀ i, PL.IsPLMap 𝓘(ℝ, ℝ) (g i)) {B : Manifold (n + 1)}
    (hB : B.IsBall) {x x' : (plMaps (n + 1) Q).Field B} (h : IsCollarImage _ x x') :
    leaderSetoid g B x' x := by
  refine ⟨(SystemOfFields.bd_eq_of_isCollarImage h).symm, ?_⟩
  obtain ⟨C, y, c, hy, hc, hl, hr⟩ := h
  filter_upwards [exists_isFull_leaders fun i ↦ isPLMap_comp (hg i) x.2.1] with θ ⟨o, ho, ho', hle⟩
  obtain ⟨e, heb, hel, her⟩ := exists_homeo_of_collaringHomeo C ho ho'
  refine ⟨e, FurtherNotions.AlexanderTrick.isIsotopicToId hB fun _ ⟨b, hb⟩ ↦ hb ▸ heb b, fun m ↦ ?_⟩
  change leaders (fun i ↦ g i ∘ x.1) θ (e m) = _
  rcases C.proj_cases m with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← hle, hel, hle]
    exact congrArg (leaders g θ) (congrFun hl m)
  · rw [← hle, her, hle]
    exact congrArg (leaders g θ) (((congrFun hr m).symm.trans (congrFun hc m)).trans
      (congrFun hy _)).symm

/-- Gluing preserves equivalence. -/
theorem leaderSetoid_glue {P R Z M : Manifold (n + 1)} {i : P → Z} {j : R → Z}
    (h : GluingSequence Z M) {x y : (plMaps (n + 1) Q).Field M} {x' y' : (plMaps (n + 1) Q).Field P}
    {z : (plMaps (n + 1) Q).Field R} (hij : Manifold.IsSum i j)
    (hx : (plMaps (n + 1) Q).Restricts (h.proj ∘ i) x x')
    (hy : (plMaps (n + 1) Q).Restricts (h.proj ∘ i) y y')
    (hx' : (plMaps (n + 1) Q).Restricts (h.proj ∘ j) x z)
    (hy' : (plMaps (n + 1) Q).Restricts (h.proj ∘ j) y z) (hxy : leaderSetoid g P x' y') :
    leaderSetoid g M x y := by
  have hp : IsPart (h.proj ∘ i) := ⟨Z, h, .first hij rfl⟩
  have hj {m : M} (hm : m ∉ range (h.proj ∘ i)) : x.1 m = y.1 m := by
    obtain ⟨u, rfl⟩ := h.proj_surjective m
    rcases IsSum.exists_left_or_right hij u with ⟨p, rfl⟩ | ⟨r, rfl⟩
    · exact absurd ⟨p, rfl⟩ hm
    · exact (congrFun hx' r).symm.trans (congrFun hy' r)
  refine ⟨plMaps_bd_eq_iff.2 fun m hm ↦ ?_, hxy.2.mono fun θ ⟨e, he, hle⟩ ↦ ?_⟩
  · by_cases hm' : m ∈ range (h.proj ∘ i)
    · obtain ⟨p, rfl⟩ := hm'
      exact (congrFun hx p).symm.trans ((plMaps_bd_eq_iff.1 hxy.1 p (hp.mem_rim hm)).trans
        (congrFun hy p))
    · exact hj hm'
  · obtain ⟨E, hE, hEp, hE0⟩ := hp.exists_extension he
    refine ⟨E, hE, fun m ↦ ?_⟩
    by_cases hm' : m ∈ range (h.proj ∘ i)
    · obtain ⟨p, rfl⟩ := hm'
      rw [hEp]
      exact (congrArg (leaders g θ) (congrFun hy (e p)).symm).trans
        ((hle p).trans (congrArg (leaders g θ) (congrFun hx p)))
    · rw [hE0 m hm', hj hm']

/-- **Equivalence of maps is compatible with gluing.** -/
def leaderCongruence (hg : ∀ i, PL.IsPLMap 𝓘(ℝ, ℝ) (g i)) :
    SystemOfFields.Congruence (plMaps (n + 1) Q) where
  setoid := leaderSetoid g
  bd_eq h := h.1
  of_extendedIsotopic {B x y} hB h := by
    induction h with
    | rel x y h =>
      rcases h with ⟨e, he, h⟩ | h
      · exact ⟨SystemOfFields.bd_eq_of_extendedIsotopic (.rel _ _ (.inl ⟨e, he, h⟩)),
          .of_forall fun θ ↦ ⟨e, he, fun m ↦ congrArg (leaders g θ) (congrFun h m).symm⟩⟩
      · exact (leaderSetoid g B).symm (leaderSetoid_of_isCollarImage hg hB h)
    | refl x => exact (leaderSetoid g B).refl x
    | symm x y _ ih => exact (leaderSetoid g B).symm ih
    | trans x y z _ _ ih ih' => exact (leaderSetoid g B).trans ih ih'
  map {M M'} e x y h := by
    have hp : IsPart e := (GluingSequence.homeo e).isPart_proj
    have he (x : (plMaps (n + 1) Q).Field M) (m : M) :
        ((plMaps (n + 1) Q).map e x).1 (e m) = x.1 m :=
      (congrFun ((plMaps (n + 1) Q).restricts_map e x) m).symm
    refine ⟨by rw [SystemOfFields.bd_map, SystemOfFields.bd_map, h.1],
      h.2.mono fun θ ⟨e', he', h⟩ ↦ ?_⟩
    obtain ⟨E, hE, hEp, -⟩ := hp.exists_extension he'
    refine ⟨E, hE, (EquivLike.surjective e).forall.2 fun m ↦ ?_⟩
    rw [hEp, he, he, h]
  glue := leaderSetoid_glue

end PLBlob

end
