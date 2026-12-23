/-
Gluing in two stages.
-/
import Canon.AlgebraicGeometry.Moduli.IntersectionData
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GluingContinuity

/-!
# Gluing in two stages

Curves glued in groups, and the results glued again, are glued along the joins of both stages.
Hence a map of moduli spaces that glues along a pattern is the composite of maps that glue along
the stages.

## Main definitions

* `StableMappingClass.Recon.GluesAlong e G joins leg`: `G` glues curves along a pattern.

## Main results

* `StableMappingClass.Recon.isGluing_comp`: gluing in two stages.
* `StableMappingClass.Recon.GluesAlong.eq`, `StableMappingClass.Recon.GluesAlong.comp`.
-/

open Function Set StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ} {ι κ : Type} {gs ns : ι → ℕ} {ls ms : κ → ℕ} {μ : κ → Type}

/-- A label in the group `k` as a label of the whole family. -/
def liftLabel (ns : ι → ℕ) (β : (Σ k, μ k) ≃ ι) (k : κ)
    (p : Σ i : μ k, Fin (ns (β ⟨k, i⟩))) : Σ v, Fin (ns v) :=
  ⟨β ⟨k, p.1⟩, p.2⟩

/-- The point of a label of the second stage. -/
def stageLabel (β : (Σ k, μ k) ≃ ι) (L : ∀ k, Fin (ms k) → Σ i : μ k, Fin (ns (β ⟨k, i⟩)))
    (p : Σ k, Fin (ms k)) : Σ v, Fin (ns v) :=
  liftLabel ns β p.1 (L p.1 p.2)

/-- **Gluing in two stages is one gluing.** -/
theorem isGluing_comp (β : (Σ k, μ k) ≃ ι) {Cs : ∀ v, StableNodalCurve (gs v) (ns v)}
    {Ds : ∀ k, StableNodalCurve (ls k) (ms k)} {C : StableNodalCurve g n}
    {J' : Set (Sym2 (Σ k, Fin (ms k)))} {L' : Fin n → Σ k, Fin (ms k)}
    {J : ∀ k, Set (Sym2 (Σ i : μ k, Fin (ns (β ⟨k, i⟩))))}
    {L : ∀ k, Fin (ms k) → Σ i : μ k, Fin (ns (β ⟨k, i⟩))} (hC : C.IsGluing Ds J' L')
    (hD : ∀ k, (Ds k).IsGluing (fun i => Cs (β ⟨k, i⟩)) (J k) (L k)) :
    C.IsGluing Cs ((⋃ k, Sym2.map (liftLabel ns β k) '' J k) ∪ Sym2.map (stageLabel β L) '' J')
      (stageLabel β L ∘ L') := by
  obtain ⟨hcov', j, hj, hbj, hnj, hmj⟩ := hC
  choose hcov i hi hbi hni hmi using hD
  obtain ⟨f, hf⟩ : ∃ f : ∀ v, (Cs v).carrier → C.carrier,
      ∀ k x, f (β ⟨k, x⟩) = j k ∘ i k x :=
    ⟨Equiv.piCongrLeft (fun v => (Cs v).carrier → C.carrier) β fun p => j p.1 ∘ i p.1 p.2,
      fun k x => Equiv.piCongrLeft_apply_apply (P := fun v => (Cs v).carrier → C.carrier) β
        (fun p => j p.1 ∘ i p.1 p.2) ⟨k, x⟩⟩
  refine ⟨?_, f, fun v => ?_, ⟨?_, ?_⟩, ?_, fun a => ?_⟩
  · rintro ⟨v, a⟩
    obtain ⟨⟨k, x⟩, rfl⟩ := β.surjective v
    rcases hcov k ⟨x, a⟩ with ⟨b, hb⟩ | ⟨z, hz, hp⟩
    · have hb' : stageLabel β L ⟨k, b⟩ = ⟨β ⟨k, x⟩, a⟩ := congrArg (liftLabel ns β k) hb
      rcases hcov' ⟨k, b⟩ with ⟨c, hc⟩ | ⟨z, hz, hp⟩
      · exact Or.inl ⟨c, by rw [comp_apply, hc, hb']⟩
      · exact Or.inr ⟨_, Or.inr ⟨z, hz, rfl⟩, Sym2.mem_map.2 ⟨_, hp, hb'⟩⟩
    · exact Or.inr ⟨_, Or.inl (mem_iUnion.2 ⟨k, z, hz, rfl⟩), Sym2.mem_map.2 ⟨_, hp, rfl⟩⟩
  · obtain ⟨⟨k, x⟩, rfl⟩ := β.surjective v
    rw [hf]
    exact ⟨(hj k).1.comp (hi k x).1, (hj k).2.comp (hi k x).2⟩
  · rintro ⟨v, a⟩ ⟨w, b⟩ h
    obtain ⟨⟨k, x⟩, rfl⟩ := β.surjective v
    obtain ⟨⟨l, y⟩, rfl⟩ := β.surjective w
    simp only [hf, comp_apply] at h
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (hbj.1 (a₁ := ⟨k, i k x a⟩) (a₂ := ⟨l, i l y b⟩) h)
    obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.1
      ((hbi k).1 (a₁ := ⟨x, a⟩) (a₂ := ⟨y, b⟩) (eq_of_heq h'))
    rw [eq_of_heq h'']
  · intro y
    obtain ⟨⟨k, d⟩, rfl⟩ := hbj.2 y
    obtain ⟨⟨x, a⟩, rfl⟩ := (hbi k).2 d
    exact ⟨⟨β ⟨k, x⟩, a⟩, congrFun (hf k x) a⟩
  · rw [hnj, ← β.surjective.iUnion_comp fun v => Sym2.map (f v) '' (Cs v).nodePairs, iUnion_sigma]
    simp only [hni, image_union, image_iUnion, ← image_comp, iUnion_union_distrib, ← union_assoc,
      comp_def, Sym2.map_map, hf, liftLabel, stageLabel, hmi]
  · rw [hmj, hmi]
    exact (congrFun (hf _ _) _).symm

variable {M : ModuliIntersectionData.{1}} (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)

/-- **The map `G` glues curves along `joins` and `leg`.** -/
def GluesAlong (G : C(∀ v, M.space (gs v) (ns v), M.space g n))
    (joins : Set (Sym2 (Σ v, Fin (ns v)))) (leg : Fin n → Σ v, Fin (ns v)) : Prop :=
  ∀ (Cs : ∀ v, StableNodalCurve (gs v) (ns v)) (C : StableNodalCurve g n),
    C.IsGluing Cs joins leg → e g n (G fun v => (e _ _).symm (.mk (Cs v))) = .mk C

/-- The part of a family in the group `k`. -/
def restrictGroup (gs ns : ι → ℕ) (β : (Σ k, μ k) ≃ ι) (k : κ) :
    C(∀ v, M.space (gs v) (ns v), ∀ i : μ k, M.space (gs (β ⟨k, i⟩)) (ns (β ⟨k, i⟩))) :=
  ⟨fun x i => x (β ⟨k, i⟩), continuous_pi fun _ => continuous_apply _⟩

variable {e}

/-- Along every pattern some map glues. -/
theorem exists_gluesAlong [Fintype ι] {joins : Set (Sym2 (Σ v, Fin (ns v)))}
    {leg : Fin n → Σ v, Fin (ns v)} (h : IsGluingPattern gs ns g n joins leg) :
    ∃ G : C(∀ v, M.space (gs v) (ns v), M.space g n), GluesAlong e G joins leg := by
  refine ⟨((e g n).symm : C(_, _)).comp ((glueMap h).comp
    ⟨fun x v => e _ _ (x v), continuous_pi fun v => (e _ _).continuous.comp (continuous_apply v)⟩),
    fun Cs C hC => ?_⟩
  simp [glueMap_eq h hC]

/-- **At most one map glues along a pattern.** -/
theorem GluesAlong.eq [Fintype ι] {G G' : C(∀ v, M.space (gs v) (ns v), M.space g n)}
    {joins : Set (Sym2 (Σ v, Fin (ns v)))} {leg : Fin n → Σ v, Fin (ns v)}
    (h : IsGluingPattern gs ns g n joins leg) (hG : GluesAlong e G joins leg)
    (hG' : GluesAlong e G' joins leg) : G = G' := by
  refine ContinuousMap.ext fun x => ?_
  choose Cs hCs using fun v => exists_mk_eq (e _ _ (x v))
  obtain ⟨C, hC⟩ := exists_isGluing h Cs
  have hx : (fun v => (e _ _).symm (StableNodalCurve.Moduli.mk (Cs v))) = x :=
    funext fun v => by rw [hCs, Homeomorph.symm_apply_apply]
  exact (e g n).injective (by rw [← hx, hG Cs C hC, hG' Cs C hC])

/-- **The composite of maps that glue along two stages** glues along their composite. -/
theorem GluesAlong.comp [Fintype κ] [∀ k, Fintype (μ k)] (β : (Σ k, μ k) ≃ ι)
    {J' : Set (Sym2 (Σ k, Fin (ms k)))} {L' : Fin n → Σ k, Fin (ms k)}
    {J : ∀ k, Set (Sym2 (Σ i : μ k, Fin (ns (β ⟨k, i⟩))))}
    {L : ∀ k, Fin (ms k) → Σ i : μ k, Fin (ns (β ⟨k, i⟩))}
    (h' : IsGluingPattern ls ms g n J' L')
    (h : ∀ k, IsGluingPattern (fun i => gs (β ⟨k, i⟩)) (fun i => ns (β ⟨k, i⟩)) (ls k) (ms k)
      (J k) (L k))
    {G' : C(∀ k, M.space (ls k) (ms k), M.space g n)}
    {G : ∀ k, C(∀ i, M.space (gs (β ⟨k, i⟩)) (ns (β ⟨k, i⟩)), M.space (ls k) (ms k))}
    (hG' : GluesAlong e G' J' L') (hG : ∀ k, GluesAlong e (G k) (J k) (L k)) :
    GluesAlong e (G'.comp (ContinuousMap.pi fun k => (G k).comp (restrictGroup gs ns β k)))
      ((⋃ k, Sym2.map (liftLabel ns β k) '' J k) ∪ Sym2.map (stageLabel β L) '' J')
      (stageLabel β L ∘ L') := by
  intro Cs C hC
  choose Ds hDs using fun k => exists_isGluing (h k) fun i => Cs (β ⟨k, i⟩)
  obtain ⟨C', hC'⟩ := exists_isGluing h' Ds
  rw [← mk_eq_of_isGluing (isGluing_comp β hC' hDs) hC fun _ => rfl, ← hG' Ds C' hC']
  refine congrArg (fun y => e g n (G' y)) (funext fun k => ?_)
  exact (e _ _).eq_symm_apply.2 (hG k _ _ (hDs k))

end StableMappingClass.Recon
