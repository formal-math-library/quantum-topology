/-
A simplex of morphisms with one parametrised vertex is parametrised.
-/
import Canon.Lemmas.CobordismProgram.LongManifold.Extension
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.CollarTransport
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Parametrisations
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Squash
import Canon.Lemmas.StableMappingClass.GroupCompletion.HomologyIso

/-!
# Parametrised components

A family of bordisms between two fixed ends over an extended simplex is trivial relative to the
ends, so when it uses finitely many coordinates a parametrisation of one of its members extends to
the whole family.  Squashing the parameters deforms every family with a parametrised vertex into
such a one, so the parametrised members include into the component by an isomorphism in homology.

## Main results

* `StableMappingClass.Classifying.Marking.IsParametrised.exists_extend_vertex`
* `StableMappingClass.Classifying.Marking.mem_component_of_map_mem`
* `StableMappingClass.Classifying.Marking.exists_isParametrised_point`
* `StableMappingClass.Classifying.Marking.isHomologyIso_componentInclusion`
-/

open CategoryTheory Bundle Set Filter Topology Function HigherBord CobordismProgram Opposite
open CobordismProgram.LongManifold
open StableMappingClass.PositiveBoundary (slice slice_preimage_map slice_preimage_reparam
  mem_slice_iff)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Classifying

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {A B : CobObj F E 2 0} {l : ℕ}

/-- The cylinder of a constant family does not depend on the parameter. -/
theorem mem_constObj_cylinder_congr {z z' : GraphInf F E 1 l}
    (h₁ : z'.1.1.1 = z.1.1.1) (h₂ : z'.1.1.2.1 = z.1.1.2.1) (h₃ : z'.1.2 = z.1.2)
    (h₄ : z'.2 = z.2) : z' ∈ (constObj A l).cylinder ↔ z ∈ (constObj A l).cylinder := by
  have e : GraphInf.map (fun _ => (0 : Fin 1)) z' = GraphInf.map (fun _ => (0 : Fin 1)) z :=
    Prod.ext (Prod.ext (Prod.ext h₁ (Prod.ext h₂ (Subsingleton.elim _ _))) h₃) h₄
  exact Iff.of_eq (congrArg (· ∈ A.cylinder) e)

/-- A long graph that is constant near the ends has a constant family of points there. -/
theorem mem_of_longGraph_eq {r : ℕ} {M : Set (Total r 1 l)}
    {f : verticalBundle M → TotalSpace F E} {A' : CobObj F E 2 0}
    {G : Set (GraphInf F E 1 l)} (hG : bundleGraph f = G) {x : Total r 1 l} (hx : x ∈ M)
    {s : ExtSimplex l}
    (hcol : ∀ z : GraphInf F E 1 l, z.1.1.2.1 = x.2.1 →
      z.1.1.2.2 = x.2.2 ∨ z.1.1.2.2 = s → (z ∈ G ↔ z ∈ (constObj A' l).cylinder)) :
    ((x.1, x.2.1, s) : Total r 1 l) ∈ M := by
  let q : verticalBundle M := ⟨(x, 0), hx, Submodule.zero_mem _⟩
  let z : GraphInf F E 1 l := ((x.toInf, (extendZero r 0, (0 : Fin 1 → ℝ))), f q)
  let z' : GraphInf F E 1 l :=
    (((extendZero r x.1, x.2.1, s), (extendZero r 0, (0 : Fin 1 → ℝ))), f q)
  have hz : z ∈ (constObj A' l).cylinder :=
    (hcol z rfl (Or.inl rfl)).1 (hG ▸ ⟨q, rfl⟩)
  have hz' : z' ∈ bundleGraph f := hG.symm ▸ (hcol z' rfl (Or.inr rfl)).2
    ((mem_constObj_cylinder_congr (z := z) (z' := z') rfl rfl rfl rfl).2 hz)
  have hmem : z'.1.1 ∈ (fun w : GraphInf F E 1 l => w.1.1) '' bundleGraph f :=
    mem_image_of_mem _ hz'
  rw [image_bundleGraph] at hmem
  exact (Total.toInf_injective.mem_set_image
    (a := ((x.1, x.2.1, s) : Total r 1 l))).1 hmem

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

namespace Marking

variable {K : Marking A B S}

/-- **A parametrisation of a vertex extends to a simplex in one euclidean space.** -/
theorem IsParametrised.exists_extend_vertex {G : Set (GraphInf F E 1 l)}
    (hG : IsHomGraph A B l G) {n : ℕ} (hn : IsSupportedBelow n G) {v : Fin (l + 1)} {φ₀ : S → ExtSimplex 0 → (ℕ → ℝ) × ℝ}
    (h₀ : K.IsParametrised 0 (φ₀, GraphInf.map (fun _ => v) ⁻¹' G)) :
    ∃ φ, K.IsParametrised l (φ, G) := by
  obtain ⟨W, hW⟩ := hG
  subst hW
  obtain ⟨hφ₀, -, hslice₀⟩ := h₀
  replace hφ₀ : K.emb.IsEmbeddingFamily 0 φ₀ := hφ₀
  replace hslice₀ : ∀ s, slice (GraphInf.map (fun _ => v) ⁻¹' W.graph) s =
      range fun p => φ₀ p s := hslice₀
  obtain ⟨n₀, hn₀⟩ := hφ₀.exists_slabModel K.notMem_Ioo
  obtain ⟨nA, hnA⟩ := A.isFamily.exists_support_zero
  obtain ⟨nB, hnB⟩ := B.isFamily.exists_support_zero
  have hlong : IsSupportedBelow (max (max n nA) nB)
      (longGraph (CobHom.bordism W : constObj A l ⟶ constObj B l)) := by
    refine ((hn.union (G' := (constObj A l).cylinder) fun z hz => hnA _ hz).union
      (G' := (constObj B l).cylinder) fun z hz => hnB _ hz).mono le_rfl ?_
    rintro z ((hz | hz) | hz)
    · exact .inl (.inr hz.1)
    · exact .inl (.inl hz)
    · exact .inr hz.1
  obtain ⟨r, hn₀r, hr₀r⟩ : ∃ r, n₀ ≤ r ∧ max (max n nA) nB ≤ r :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨g₀, hg₀, hφg₀⟩ := hn₀ r hn₀r
  obtain ⟨M, f, hM, -, hfG⟩ :=
    (isStructuredFamily_longGraph (CobHom.bordism W : constObj A l ⟶ constObj B l))
      |>.exists_isFamily_of_support_ge isOpen_univ hlong hr₀r
  replace hφg₀ : ∀ p s, φ₀ p s = toInfinity (g₀ p s) := hφg₀
  set a := K.emb.lower
  set b := K.emb.upper
  have htA : ∀ s : ExtSimplex l, (constObj A l).time s = a := fun s => by
    rw [constObj_time]; exact K.lower_eq.symm
  have htB : ∀ s : ExtSimplex l, (constObj B l).time s = b := fun s => by
    rw [constObj_time]; exact K.upper_eq.symm
  -- the collars
  obtain ⟨εl, hεlc, hεl, hl⟩ :=
    exists_collar_longGraph_left (CobHom.bordism W : constObj A l ⟶ constObj B l)
  obtain ⟨εr, hεrc, hεr, hr⟩ :=
    exists_collar_longGraph_right (CobHom.bordism W : constObj A l ⟶ constObj B l)
  set ε : ExtSimplex l → ℝ := fun s => min (εl s) (εr s)
  have hprod : IsConstantNear M a b ε := by
    intro x hx s
    refine ⟨fun h1 h2 => mem_of_longGraph_eq (A' := A) hfG hx fun z hz1 hz2 => hl z ?_,
      fun h1 h2 => mem_of_longGraph_eq (A' := B) hfG hx fun z hz1 hz2 => hr z ?_⟩
    · rw [htA]
      show z.1.1.2.1 0 < a + εl z.1.1.2.2
      have h3 := min_le_left (εl z.1.1.2.2) (εr z.1.1.2.2)
      rcases hz2 with e | e <;> rw [e] at h3 ⊢ <;> rw [hz1] <;> linarith
    · rw [htB]
      show b - εr z.1.1.2.2 < z.1.1.2.1 0
      have h3 := min_le_right (εl z.1.1.2.2) (εr z.1.1.2.2)
      rcases hz2 with e | e <;> rw [e] at h3 ⊢ <;> rw [hz1] <;> linarith
  obtain ⟨L, hL, hcurve, hflat⟩ :=
    exists_collarConnection hM (hεlc.min hεrc) (fun s => lt_min (hεl s) (hεr s)) hprod
  -- the slices are the parts of the family between the levels
  have hmemS : ∀ x ∈ M, x.2.1 0 ∈ Icc a b →
      ((extendZero r x.1, x.2.1 0) : (ℕ → ℝ) × ℝ) ∈ slice W.graph x.2.2 := by
    intro x hx hI
    let q : verticalBundle M := ⟨(x, 0), hx, Submodule.zero_mem _⟩
    refine mem_slice_iff.2 ⟨((x.toInf, (extendZero r 0, (0 : Fin 1 → ℝ))), f q), ?_, rfl, rfl, rfl⟩
    refine (mem_longGraph_bordism W ?_ ?_).1 (hfG ▸ ⟨q, rfl⟩)
    · rw [htA]; exact hI.1
    · rw [htB]; exact hI.2
  have hSmem : ∀ s, ∀ p ∈ slice W.graph s, ∃ x ∈ M, x.2.2 = s ∧
      ((extendZero r x.1, x.2.1 0) : (ℕ → ℝ) × ℝ) = p ∧ x.2.1 0 ∈ Icc a b := by
    intro s p hp
    obtain ⟨z, hz, h1, h2, h3⟩ := mem_slice_iff.1 hp
    obtain ⟨q, hq⟩ : z ∈ bundleGraph f := hfG ▸ Or.inl (Or.inr hz)
    have e : q.1.1.toInf = z.1.1 := congrArg (fun w => w.1.1) hq
    refine ⟨q.1.1, q.2.1, ?_, Prod.ext ?_ ?_, ?_⟩
    · exact (congrArg (fun w => w.2.2) e).trans h3
    · exact (congrArg (fun w => w.1) e).trans h1
    · exact (congrFun (congrArg (fun w => w.2.1) e) 0).trans h2
    · have ha := W.time_le_graphTime z hz
      have hb := W.graphTime_le_time z hz
      rw [htA] at ha
      rw [htB] at hb
      rw [show q.1.1.2.1 0 = graphTime z from congrFun (congrArg (fun w => w.2.1) e) 0]
      exact ⟨ha, hb⟩
  -- the parametrised vertex in the family
  set sv : ExtSimplex l := ExtSimplex.vertex v
  set v₀ : ExtSimplex 0 := ExtSimplex.vertex 0
  let x₀ : S → Total r 1 l := fun q => ((g₀ q v₀).1, (fun _ => (g₀ q v₀).2), sv)
  have hslicev : (range fun q => φ₀ q v₀) = slice W.graph sv := by
    rw [← hslice₀ v₀, slice_preimage_map, ExtSimplex.map_vertex]
  have hx₀ : ∀ q, x₀ q ∈ M ∧ (x₀ q).2.1 0 ∈ Icc a b := by
    intro q
    obtain ⟨x, hx, hxs, hxp, hI⟩ := hSmem sv (φ₀ q v₀) (hslicev ▸ mem_range_self q)
    rw [hφg₀] at hxp
    have e1 : x.1 = (g₀ q v₀).1 := extendZero_injective r (congrArg Prod.fst hxp)
    have e : x = x₀ q := Prod.ext e1 (Prod.ext (funext fun i => by
      rw [Subsingleton.elim i 0]; exact congrArg Prod.snd hxp) hxs)
    exact e ▸ ⟨hx, hI⟩
  -- the moved parametrisation
  let Φ : S → ExtSimplex l → Ambient r 1 l := fun q s =>
    LineTransport.endPoint univ L (x₀ q).toAmbient (s.1 - sv.1)
  let g : S → ExtSimplex l → (Fin r → ℝ) × ℝ := fun q s => ((Φ q s).1, (Φ q s).2.1 0)
  have hy : ∀ q s, ∃ y ∈ M, y.2.1 0 ∈ Icc a b ∧ y.2.2 = s ∧ Φ q s = y.toAmbient ∧
      LineTransport.endPoint univ L y.toAmbient (sv.1 - s.1) = (x₀ q).toAmbient ∧
      ContDiffAt ℝ ∞ (fun p : Ambient r 1 l × (Fin (l + 1) → ℝ) =>
        LineTransport.endPoint univ L p.1 p.2) (y.toAmbient, sv.1 - s.1) ∧
      ContDiffAt ℝ ∞ (fun p : Ambient r 1 l × (Fin (l + 1) → ℝ) =>
        LineTransport.endPoint univ L p.1 p.2) ((x₀ q).toAmbient, s.1 - sv.1) := by
    intro q s
    obtain ⟨γ, hγ0, hγ, y, hy, hyI, hys, hy1⟩ := hcurve _ (hx₀ q).1 (hx₀ q).2 s
    have he : Φ q s = y.toAmbient :=
      (LineTransport.endPoint_eq isOpen_univ hL hγ hγ0).trans hy1
    refine ⟨y, hy, hyI, hys, he, ?_, ?_, ?_⟩
    · have h := LineTransport.endPoint_endPoint_neg isOpen_univ hL hγ
      rw [LineTransport.endPoint_eq isOpen_univ hL hγ rfl, hy1, hγ0, neg_sub] at h
      exact h
    · have h := LineTransport.contDiffAt_endPoint isOpen_univ hL hγ.reverse
      simp only [sub_zero, hy1, neg_sub] at h
      exact h
    · have h := LineTransport.contDiffAt_endPoint isOpen_univ hL hγ
      rw [hγ0] at h
      exact h
  have hgy : ∀ q s, ∀ y : Total r 1 l, Φ q s = y.toAmbient → y.2.2 = s →
      ((g q s).1, (fun _ : Fin 1 => (g q s).2), s) = y := fun q s y he hys => by
    refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) hys.symm)
    · exact congrArg (fun e : Ambient r 1 l => e.1) he
    · rw [Subsingleton.elim i 0]
      exact congrFun (congrArg (fun e : Ambient r 1 l => e.2.1) he) 0
  have hsmooth : IsSmoothFamily (𝓡∂ 2) g := by
    obtain ⟨G₀, hG₀, hG₀g⟩ := hg₀.smooth
    let Pr : Ambient r 1 l →L[ℝ] (Fin r → ℝ) × ℝ :=
      (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 1 => ℝ) 0).comp ((ContinuousLinearMap.fst ℝ _ _).comp
          (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin 1 → ℝ) × (Fin (l + 1) → ℝ)))))
    refine ⟨fun w => g w.1 (simplexPoint w.2), ?_, fun p s => by
      show g p (simplexPoint s.1) = g p s
      rw [simplexPoint_val]⟩
    have hx : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient r 1 l) ∞ fun q : S => (x₀ q).toAmbient := by
      have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × ℝ) ∞ fun q => g₀ q v₀ := by
        simpa [hG₀g, Function.comp_def] using
          hG₀.comp (contMDiff_id.prodMk contMDiff_const : ContMDiff (𝓡∂ 2)
            ((𝓡∂ 2).prod 𝓘(ℝ, Fin 1 → ℝ)) ∞ fun q : S => (q, v₀.1))
      have h2 : ContDiff ℝ ∞ fun u : (Fin r → ℝ) × ℝ =>
          ((u.1, (fun _ => u.2), sv.1) : Ambient r 1 l) :=
        contDiff_fst.prodMk ((contDiff_pi.2 fun _ => contDiff_snd).prodMk contDiff_const)
      exact h2.contMDiff.comp h1
    intro w
    obtain ⟨y, -, -, -, -, -, -, hd⟩ := hy w.1 (simplexPoint w.2)
    have harg : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ))
        𝓘(ℝ, Ambient r 1 l × (Fin (l + 1) → ℝ)) ∞
        (fun w : S × (Fin (l + 1) → ℝ) => ((x₀ w.1).toAmbient, (simplexPoint w.2).1 - sv.1)) w :=
      ((hx.comp contMDiff_fst).prodMk_space
        ((contDiff_simplexPoint.sub contDiff_const).contMDiff.comp contMDiff_snd)) w
    exact Pr.contDiff.contMDiff.contMDiffAt.comp w (hd.contMDiffAt.comp w harg)
  have hinj : ∀ s, Function.Injective fun q => g q s := by
    intro s q q' hqq
    obtain ⟨y, -, -, hys, he, hback, -⟩ := hy q s
    obtain ⟨y', -, -, hys', he', hback', -⟩ := hy q' s
    have e : y = y' := by
      rw [← hgy q s y he hys, ← hgy q' s y' he' hys',
        show g q s = g q' s from hqq]
    subst e
    have h := Total.toAmbient_injective (hback.symm.trans hback')
    exact hg₀.injective v₀ (Prod.ext (congrArg (fun x => x.1) h)
      (congrFun (congrArg (fun x => x.2.1) h) 0))
  have himm : ∀ s q, Function.Injective
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × ℝ) (fun q => g q s) q) := by
    intro s q
    obtain ⟨G', hG', hG'g⟩ := hsmooth
    have hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × ℝ) (fun q => g q s) q := by
      have : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × ℝ) ∞ fun q => G' (q, s.1) :=
        hG'.comp (contMDiff_id.prodMk contMDiff_const)
      simpa [hG'g] using (this.mdifferentiable (by simp)) q
    let Ψ : (Fin r → ℝ) × ℝ → (Fin r → ℝ) × ℝ := fun p =>
      ((LineTransport.endPoint univ L (p.1, (fun _ => p.2), s.1) (sv.1 - s.1)).1,
        (LineTransport.endPoint univ L (p.1, (fun _ => p.2), s.1) (sv.1 - s.1)).2.1 0)
    have hΨg : ∀ q', Ψ (g q' s) = g₀ q' v₀ := fun q' => by
      obtain ⟨y, -, -, hys, he, hback, -⟩ := hy q' s
      have e : (((g q' s).1, (fun _ => (g q' s).2), s.1) : Ambient r 1 l) = y.toAmbient :=
        congrArg Total.toAmbient (hgy q' s y he hys)
      simp only [Ψ, e, hback]
      rfl
    obtain ⟨y, -, -, hys, he, -, hyd, -⟩ := hy q s
    have e : (((g q s).1, (fun _ => (g q s).2), s.1) : Ambient r 1 l) = y.toAmbient :=
      congrArg Total.toAmbient (hgy q s y he hys)
    have hΨd : DifferentiableAt ℝ Ψ (g q s) := by
      have harg : ContDiffAt ℝ ∞ (fun p : (Fin r → ℝ) × ℝ =>
          (((p.1, (fun _ => p.2), s.1) : Ambient r 1 l), sv.1 - s.1)) (g q s) :=
        (contDiffAt_fst.prodMk ((contDiffAt_pi.2 fun _ => contDiffAt_snd).prodMk
          contDiffAt_const)).prodMk contDiffAt_const
      have h := ContDiffAt.comp (g := fun p : Ambient r 1 l × (Fin (l + 1) → ℝ) =>
        LineTransport.endPoint univ L p.1 p.2) (g q s) (by rw [e]; exact hyd) harg
      exact ((h.fst.prodMk ((contDiffAt_pi.1 h.snd.fst) 0))).differentiableAt (by simp)
    exact injective_mfderiv_of_eventuallyEq_comp hd hΨd
      (Eventually.of_forall hΨg) (hg₀.immersion v₀ q)
  have hIoo : ∀ q ∉ (𝓡∂ 2).boundary S, ∀ s, (g q s).2 ∈ Ioo a b := by
    intro q hq s
    obtain ⟨y, hyM, hyI, hys, he, hback, -⟩ := hy q s
    have hgt : (g q s).2 = y.2.1 0 :=
      congrFun (congrArg (fun e : Ambient r 1 l => e.2.1) he) 0
    have h0 : (x₀ q).2.1 0 ∈ Ioo a b := hg₀.mem_Ioo q hq v₀
    have hne : ∀ c, (∀ τ : ℝ, c ≤ a + ε (simplexPoint (y.2.2.1 + τ • (sv.1 - y.2.2.1))) / 2) ∨
        (∀ τ : ℝ, b - ε (simplexPoint (y.2.2.1 + τ • (sv.1 - y.2.2.1))) / 2 ≤ c) →
        y.2.1 0 = c → (x₀ q).2.1 0 = c := by
      intro c hc hyc
      have h := hflat y hyM sv (hc.imp (fun h τ _ => hyc ▸ h τ) fun h τ _ => hyc ▸ h τ)
      rw [show y.2.2.1 = s.1 from congrArg Subtype.val hys, hback] at h
      rw [← hyc]
      exact congrFun (congrArg (fun e : Ambient r 1 l => e.2.1) h) 0
    rw [hgt]
    refine ⟨lt_of_le_of_ne hyI.1 fun h => ?_, lt_of_le_of_ne hyI.2 fun h => ?_⟩
    · exact h0.1.ne' (hne a (Or.inl fun τ => by
        linarith [lt_min (hεl (simplexPoint (y.2.2.1 + τ • (sv.1 - y.2.2.1))))
          (hεr (simplexPoint (y.2.2.1 + τ • (sv.1 - y.2.2.1))))]) h.symm)
    · exact h0.2.ne (hne b (Or.inr fun τ => by
        linarith [lt_min (hεl (simplexPoint (y.2.2.1 + τ • (sv.1 - y.2.2.1))))
          (hεr (simplexPoint (y.2.2.1 + τ • (sv.1 - y.2.2.1))))]) h)
  refine ⟨fun q s => toInfinity (g q s), ⟨⟨r, g, hsmooth, fun _ _ => rfl, himm⟩,
    fun s => toInfinity_injective.comp (hinj s), fun bd hbd s => ?_, hIoo⟩, ⟨W, rfl⟩, fun s => ?_⟩
  · -- near the boundary
    have hε' : Continuous fun p : (S × ExtSimplex l) × ℝ =>
        ε (simplexPoint (sv.1 + p.2 • (p.1.2.1 - sv.1))) :=
      (hεlc.min hεrc).comp (continuous_simplexPoint.comp (continuous_const.add
        (continuous_snd.smul ((continuous_subtype_val.comp
          (continuous_snd.comp continuous_fst)).sub continuous_const))))
    have ht : Continuous fun p : (S × ExtSimplex l) × ℝ => (K.emb.toFun p.1.1).2 :=
      continuous_snd.comp (K.emb.contMDiff.continuous.comp (continuous_fst.comp continuous_fst))
    have hnear : ∀ᶠ w : S × ExtSimplex l in 𝓝 (bd, s),
        (∀ τ ∈ Icc (0 : ℝ) 1,
          (K.emb.toFun w.1).2 ≤ a + ε (simplexPoint (sv.1 + τ • (w.2.1 - sv.1))) / 2) ∨
        ∀ τ ∈ Icc (0 : ℝ) 1,
          b - ε (simplexPoint (sv.1 + τ • (w.2.1 - sv.1))) / 2 ≤ (K.emb.toFun w.1).2 := by
      rcases K.boundary_time bd hbd with e | e
      · refine (isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_).mono
          fun w hw => Or.inl hw
        exact (ht.continuousAt.eventually_lt
          (continuous_const.add (hε'.div_const 2)).continuousAt (by
            simp only [e, Pi.add_apply]
            linarith [lt_min (hεl (simplexPoint (sv.1 + τ • (s.1 - sv.1))))
              (hεr (simplexPoint (sv.1 + τ • (s.1 - sv.1))))])).mono fun p hp => hp.le
      · refine (isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_).mono
          fun w hw => Or.inr hw
        exact ((continuous_const.sub (hε'.div_const 2)).continuousAt.eventually_lt
          ht.continuousAt (by
            simp only [e, Pi.sub_apply]
            linarith [lt_min (hεl (simplexPoint (sv.1 + τ • (s.1 - sv.1))))
              (hεr (simplexPoint (sv.1 + τ • (s.1 - sv.1))))])).mono fun p hp => hp.le
    have hφe : ∀ᶠ w : S × ExtSimplex l in 𝓝 (bd, s),
        φ₀ w.1 v₀ = toInfinity (K.emb.toFun w.1) :=
      ((continuous_fst.prodMk continuous_const :
        Continuous fun w : S × ExtSimplex l => (w.1, v₀)).continuousAt (x := (bd, s))).eventually
        (hφ₀.near bd hbd v₀)
    filter_upwards [hnear, hφe] with w hw hwe
    have hx : (x₀ w.1).2.1 0 = (K.emb.toFun w.1).2 := by
      rw [hφg₀] at hwe
      exact congrArg Prod.snd hwe
    have he : Φ w.1 w.2 = ((x₀ w.1).1, (x₀ w.1).2.1, w.2.1) :=
      hflat _ (hx₀ w.1).1 w.2 (hw.imp (fun h τ hτ => hx ▸ h τ hτ) fun h τ hτ => hx ▸ h τ hτ)
    show toInfinity ((Φ w.1 w.2).1, (Φ w.1 w.2).2.1 0) = _
    rw [he, ← hwe, hφg₀]
  · -- the slices
    ext p
    constructor
    · intro hp
      obtain ⟨x, hx, hxs, hxp, hI⟩ := hSmem s p hp
      obtain ⟨γ, hγ0, hγ, y, hyM, hyI, hys, hy1⟩ := hcurve x hx hI sv
      have hyS := hmemS y hyM hyI
      rw [hys, ← hslicev] at hyS
      obtain ⟨q, hq⟩ := hyS
      simp only [hφg₀] at hq
      have hq1 : y = x₀ q := Prod.ext (extendZero_injective r (congrArg Prod.fst hq)).symm
        (Prod.ext (funext fun i => by
          rw [Subsingleton.elim i 0]; exact (congrArg Prod.snd hq).symm) hys)
      have he : Φ q s = x.toAmbient := by
        have h := LineTransport.endPoint_endPoint_neg isOpen_univ hL hγ
        rw [LineTransport.endPoint_eq isOpen_univ hL hγ rfl, hy1, hγ0, neg_sub, hq1, hxs] at h
        exact h
      refine ⟨q, ?_⟩
      show toInfinity ((Φ q s).1, (Φ q s).2.1 0) = p
      rw [he]
      exact hxp
    · rintro ⟨q, rfl⟩
      obtain ⟨y, hyM, hyI, hys, he, -⟩ := hy q s
      have h := hmemS y hyM hyI
      rw [hys] at h
      show toInfinity ((Φ q s).1, (Φ q s).2.1 0) ∈ slice W.graph s
      rw [he]
      exact h

/-- A parametrised member is supported below some index. -/
theorem IsParametrised.exists_support
    {x : (S → ExtSimplex l → (ℕ → ℝ) × ℝ) × Set (GraphInf F E 1 l)}
    (h : K.IsParametrised l x) : ∃ n, IsSupportedBelow n x.2 := by
  obtain ⟨n, g, -, hg, -⟩ := h.1.exists_model
  refine ⟨n, fun z hz i hi => ?_⟩
  have hp : ((z.1.1.1, graphTime z) : (ℕ → ℝ) × ℝ) ∈ slice x.2 (graphParam z) :=
    mem_slice_iff.2 ⟨z, hz, rfl, rfl, rfl⟩
  rw [h.2.2] at hp
  obtain ⟨q, hq⟩ := hp
  rw [← show (x.1 q (graphParam z)).1 = z.1.1.1 from congrArg Prod.fst hq, hg]
  exact dif_neg (Nat.not_lt.2 hi)

/-- Squashing a simplex. -/
def squashSimplex {D : SimplexCategoryᵒᵖ} (τ : Fin (D.unop.len + 1) → ℝ)
    (G : (homSSet A B).obj D) : (homSSet A B).obj D :=
  ⟨squashGraph τ G.1, G.2.squashed τ⟩

/-- A simplex in one euclidean space with a parametrised vertex is parametrised. -/
theorem mem_paramComponent_of_support {D : SimplexCategoryᵒᵖ} (θ : D ⟶ op ⦋0⦌)
    (G : (homSSet A B).obj D) {n : ℕ} (hn : IsSupportedBelow n G.1)
    (h : (homSSet A B).map θ G ∈ K.paramComponent.obj (op ⦋0⦌)) :
    G ∈ K.paramComponent.obj D := by
  obtain ⟨φ₀, hφ₀⟩ := (K.mem_paramComponent_iff _).1 h
  refine (K.mem_paramComponent_iff G).2 (IsParametrised.exists_extend_vertex G.2 hn
    (v := θ.unop.toOrderHom 0) (φ₀ := φ₀) ?_)
  have e : ⇑θ.unop.toOrderHom = fun _ => θ.unop.toOrderHom 0 :=
    funext fun i => congrArg _ (Fin.fin_one_eq_zero i)
  rw [← e]
  exact hφ₀

/-- The squash has the same vertices. -/
theorem map_squashSimplex_vertex {D : SimplexCategoryᵒᵖ} (θ : D ⟶ op ⦋0⦌)
    (τ : Fin (D.unop.len + 1) → ℝ) (G : (homSSet A B).obj D) :
    (homSSet A B).map θ (squashSimplex τ G) = (homSSet A B).map θ G := by
  have e : ⇑θ.unop.toOrderHom = fun _ => θ.unop.toOrderHom 0 :=
    funext fun i => congrArg _ (Fin.fin_one_eq_zero i)
  refine Subtype.ext ?_
  show GraphInf.map θ.unop.toOrderHom ⁻¹' squashGraph τ G.1 = GraphInf.map θ.unop.toOrderHom ⁻¹' G.1
  rw [e]
  exact squashGraph_vertex τ G.1 _

/-- The squash commutes with the simplicial maps. -/
theorem map_squashSimplex {D D' : SimplexCategoryᵒᵖ} (θ : D ⟶ D')
    (τ : Fin (D.unop.len + 1) → ℝ) (G : (homSSet A B).obj D) :
    (homSSet A B).map θ (squashSimplex τ G) =
      squashSimplex (τ ∘ θ.unop.toOrderHom) ((homSSet A B).map θ G) :=
  Subtype.ext (squashGraph_map θ.unop.toOrderHom.monotone τ G.1)

/-- Without values the squash changes nothing. -/
theorem squashSimplex_zero {D : SimplexCategoryᵒᵖ} (G : (homSSet A B).obj D) :
    squashSimplex (fun _ => 0) G = G :=
  Subtype.ext (squashGraph_zero G.1)

/-- The full squash of a simplex with a parametrised vertex is parametrised. -/
theorem squashSimplex_mem_paramComponent {D : SimplexCategoryᵒᵖ} (θ : D ⟶ op ⦋0⦌)
    (G : (homSSet A B).obj D) (h : (homSSet A B).map θ G ∈ K.paramComponent.obj (op ⦋0⦌)) :
    squashSimplex (fun _ => 1) G ∈ K.paramComponent.obj D := by
  obtain ⟨n, hn⟩ := G.2.exists_support_squashed
  exact mem_paramComponent_of_support θ _ hn (by rwa [map_squashSimplex_vertex])

/-- The component and the parametrised members have the same vertices. -/
theorem mem_component_zero_iff (G : (homSSet A B).obj (op ⦋0⦌)) :
    G ∈ K.component.obj (op ⦋0⦌) ↔ G ∈ K.paramComponent.obj (op ⦋0⦌) := by
  refine ⟨fun h => ?_, fun h => K.paramComponent_le_component _ h⟩
  have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := SimplexCategory.hom_zero_zero _
  have h0 := h 0
  rwa [e, op_id, CategoryTheory.Functor.map_id] at h0

/-- **A simplex with a vertex in the component lies in it.** -/
theorem mem_component_of_map_mem {D : SimplexCategoryᵒᵖ} (θ : D ⟶ op ⦋0⦌)
    (G : (homSSet A B).obj D) (h : (homSSet A B).map θ G ∈ K.component.obj (op ⦋0⦌)) :
    G ∈ K.component.obj D := fun v => by
  rw [← map_squashSimplex_vertex _ (fun _ => 1) G]
  exact K.paramComponent.map _
    (squashSimplex_mem_paramComponent θ G ((mem_component_zero_iff _).1 h))

/-- A squash of a simplex of the component lies in it. -/
theorem squashSimplex_mem_component {D : SimplexCategoryᵒᵖ} {G : (homSSet A B).obj D}
    (hG : G ∈ K.component.obj D) (τ : Fin (D.unop.len + 1) → ℝ) :
    squashSimplex τ G ∈ K.component.obj D := fun v => by
  rw [map_squashSimplex_vertex]
  exact hG v

/-- A squash of a parametrised simplex is parametrised. -/
theorem squashSimplex_mem {D : SimplexCategoryᵒᵖ} {G : (homSSet A B).obj D}
    (hG : G ∈ K.paramComponent.obj D) (τ : Fin (D.unop.len + 1) → ℝ) :
    squashSimplex τ G ∈ K.paramComponent.obj D := by
  obtain ⟨φ, hφ⟩ := (K.mem_paramComponent_iff G).1 hG
  obtain ⟨n, hn⟩ := hφ.exists_support
  refine mem_paramComponent_of_support (SimplexCategory.const ⦋0⦌ D.unop 0).op _
    (hn.reparam (CutsResolution.squashMap τ) (CutsResolution.sum_squashMap τ)) ?_
  rw [map_squashSimplex_vertex]
  exact K.paramComponent.map _ hG

/-- **At each parameter a member of the component has a parametrisation.** -/
theorem exists_isParametrised_point {D : SimplexCategoryᵒᵖ} {G : (homSSet A B).obj D}
    (hG : G ∈ K.component.obj D) (s : ExtSimplex D.unop.len) :
    ∃ x, K.IsParametrised 0 x ∧ ∀ t, slice x.2 t = slice G.1 s := by
  let P : (Fin 2 → ℝ) → Fin (D.unop.len + 1) → ℝ :=
    fun x => x 0 • (ExtSimplex.vertex (0 : Fin (D.unop.len + 1))).1 + x 1 • s.1
  have hP : ∀ x, ∑ j, P x j = ∑ i, x i := fun x => by
    simp only [P, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, s.2, (ExtSimplex.vertex (0 : Fin (D.unop.len + 1))).2, mul_one,
      Fin.sum_univ_two]
  have hPs : ContDiff ℝ ∞ P :=
    ((contDiff_apply ℝ ℝ 0).smul contDiff_const).add ((contDiff_apply ℝ ℝ 1).smul contDiff_const)
  have hv : ∀ i, ExtSimplex.reparam P hP (ExtSimplex.vertex i) =
      if i = 0 then ExtSimplex.vertex 0 else s := by
    intro i
    refine ExtSimplex.ext ?_
    fin_cases i <;> simp [ExtSimplex.reparam, P, ExtSimplex.vertex]
  let G₁ : (homSSet A B).obj (op ⦋1⦌) := ⟨_, G.2.reparam hPs hP⟩
  have h₀ : (homSSet A B).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op G₁ =
      (homSSet A B).map (SimplexCategory.const ⦋0⦌ D.unop 0).op G := by
    refine Subtype.ext (Set.ext fun z => Iff.of_eq (congrArg (· ∈ G.1) ?_))
    show reparamGraph P hP (GraphInf.map (fun _ => (0 : Fin 2)) z) =
      GraphInf.map (fun _ => (0 : Fin (D.unop.len + 1))) z
    refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl) rfl
    show ExtSimplex.reparam P hP (ExtSimplex.map (fun _ => (0 : Fin 2)) z.1.1.2.2) =
      ExtSimplex.map (fun _ => 0) z.1.1.2.2
    rw [Subsingleton.elim z.1.1.2.2 (ExtSimplex.vertex (0 : Fin 1)), ExtSimplex.map_vertex,
      ExtSimplex.map_vertex, hv, if_pos rfl]
  have h₁ := squashSimplex_mem_paramComponent (K := K) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op G₁
    (h₀ ▸ hG 0)
  obtain ⟨φ, hφ⟩ := (K.mem_paramComponent_iff _).1 h₁
  refine ⟨_, hφ.pullback K (fun _ : Fin 1 => (1 : Fin 2)), fun t => ?_⟩
  show slice (GraphInf.map (fun _ : Fin 1 => (1 : Fin 2)) ⁻¹'
    squashGraph (fun _ => (1 : ℝ)) (reparamGraph P hP ⁻¹' G.1)) t = slice G.1 s
  rw [squashGraph_vertex, slice_preimage_map, slice_preimage_reparam,
    Subsingleton.elim t (ExtSimplex.vertex (0 : Fin 1)), ExtSimplex.map_vertex, hv, if_neg (by decide)]

variable (K) in
/-- The inclusion of the parametrised members into the component. -/
def componentInclusion : (K.paramComponent : SSet.{0}) ⟶ K.component :=
  SSet.Subcomplex.homOfLE K.paramComponent_le_component

variable (K) in
/-- Squashing the component completely. -/
def squashComponent : (K.component : SSet.{0}) ⟶ K.paramComponent where
  app D := ↾fun G => ⟨squashSimplex (fun _ => 1) G.1,
    squashSimplex_mem_paramComponent (SimplexCategory.const ⦋0⦌ D.unop 0).op G.1 (G.2 0)⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun G =>
    Subtype.ext (map_squashSimplex θ (fun _ => 1) G.1).symm

variable (K) in
/-- The squash deforms the component into the parametrised members. -/
def componentHomotopy :
    SSet.Homotopy (𝟙 (K.component : SSet.{0})) (K.squashComponent ≫ K.componentInclusion) where
  h :=
    { app := fun D => ↾fun x : (K.component : SSet.{0}).obj D × _ =>
        ⟨squashSimplex (fun j => (((SSet.stdSimplex.objEquiv x.2).toOrderHom j : ℕ) : ℝ)) x.1.1,
          squashSimplex_mem_component x.1.2 _⟩
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun x =>
        Subtype.ext (map_squashSimplex θ
          (fun j => (((SSet.stdSimplex.objEquiv x.2).toOrderHom j : ℕ) : ℝ)) x.1.1).symm }
  h₀ := by
    refine NatTrans.ext (funext fun D => ConcreteCategory.hom_ext _ _ fun G => Subtype.ext ?_)
    exact (congrArg (squashSimplex · G.1) (funext fun _ => Nat.cast_zero)).trans
      (squashSimplex_zero G.1)
  h₁ := by
    refine NatTrans.ext (funext fun D => ConcreteCategory.hom_ext _ _ fun G => Subtype.ext ?_)
    exact congrArg (squashSimplex · G.1) (funext fun _ => Nat.cast_one)
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

variable (K) in
/-- The squash deforms the parametrised members inside themselves. -/
def paramHomotopy :
    SSet.Homotopy (𝟙 (K.paramComponent : SSet.{0})) (K.componentInclusion ≫ K.squashComponent) where
  h :=
    { app := fun D => ↾fun x : (K.paramComponent : SSet.{0}).obj D × _ =>
        ⟨squashSimplex (fun j => (((SSet.stdSimplex.objEquiv x.2).toOrderHom j : ℕ) : ℝ)) x.1.1,
          squashSimplex_mem x.1.2 _⟩
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun x =>
        Subtype.ext (map_squashSimplex θ
          (fun j => (((SSet.stdSimplex.objEquiv x.2).toOrderHom j : ℕ) : ℝ)) x.1.1).symm }
  h₀ := by
    refine NatTrans.ext (funext fun D => ConcreteCategory.hom_ext _ _ fun G => Subtype.ext ?_)
    exact (congrArg (squashSimplex · G.1) (funext fun _ => Nat.cast_zero)).trans
      (squashSimplex_zero G.1)
  h₁ := by
    refine NatTrans.ext (funext fun D => ConcreteCategory.hom_ext _ _ fun G => Subtype.ext ?_)
    exact congrArg (squashSimplex · G.1) (funext fun _ => Nat.cast_one)
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

variable (K) in
/-- **The parametrised members include into the component by an isomorphism in homology**, and
so does the squash go back. -/
theorem isHomologyIso_componentInclusion (k : Type) [CommRing k] :
    IsHomologyIso k K.componentInclusion ∧ IsHomologyIso k K.squashComponent := by
  refine ⟨⟨fun n c hc => ⟨chainMap K.squashComponent n c, isCycle_chainMap _ hc, ?_⟩,
      fun n z hz e he => ?_⟩, ⟨fun n c hc => ⟨chainMap K.componentInclusion n c,
      isCycle_chainMap _ hc, ?_⟩, fun n z hz e he => ?_⟩⟩
  · obtain ⟨e, he⟩ := exists_chainBoundary_eq_sub K.componentHomotopy c hc
    exact ⟨e, by rw [he, chainMap_id, chainMap_comp]⟩
  · obtain ⟨e', he'⟩ := exists_chainBoundary_eq_sub K.paramHomotopy z hz
    rw [chainMap_id, chainMap_comp, he, chainMap_chainBoundary] at he'
    exact ⟨e' + chainMap K.squashComponent _ e, by rw [map_add, he']; abel⟩
  · obtain ⟨e, he⟩ := exists_chainBoundary_eq_sub K.paramHomotopy c hc
    exact ⟨e, by rw [he, chainMap_id, chainMap_comp]⟩
  · obtain ⟨e', he'⟩ := exists_chainBoundary_eq_sub K.componentHomotopy z hz
    rw [chainMap_id, chainMap_comp, he, chainMap_chainBoundary] at he'
    exact ⟨e' + chainMap K.componentInclusion _ e, by rw [map_add, he']; abel⟩

end Marking

end StableMappingClass.Classifying
