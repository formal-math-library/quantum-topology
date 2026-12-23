import Canon.Other.Proofs.Lemmas.Manifold.Torsion.MiddleMonomial
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.MiddleNontrivial

/-!
# The twist of the flags about a component

Where the values on incident flags are an additive function of points of the flags that vanishes
between flags with the same faces off the core, a step value sums round a chain of faces to minus
the sum of that function between points of the faces. So when the circles of a tube of a link tend
to a component of the subcomplex, some dual cycle at it is twisted by every step value at each
parameter that is not a zero of the component of the link.

## Main results

* `Canon.EndingFlag.IsStepValue.windingSum_eq`
* `Canon.SmoothTriangulation.IsFlagSubdivision.exists_windingSum_exponentChar_ne_one`
-/

noncomputable section

open Set Function
open scoped Manifold unitInterval

namespace Canon

namespace EndingFlag

variable {V : Type*} [DecidableEq V] {ι : Type*} {face : ι → Finset V} {C C₀ : Finset V}
  {A : Type*} [AddCommGroup A] {X : Type*}

open Classical in
/-- A step value of an additive function of points of the flags sums round a chain of faces to
minus the sum of the function between the points of the faces. -/
theorem IsStepValue.windingSum_eq (hdown : ∀ s A, A ⊆ face s → A.Nonempty → ∃ t, face t = A)
    {G : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) →
        (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → A}
          (bf : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3) → X)
            (In : X → ι → Prop)
    (hIn : ∀ f g, face f.last ⊆ face g → In (bf f) g) (W : X → X → A)
    (hadd : ∀ x y z s, In x s → In y s → In z s → W x y + W y z = W x z)
    (hGW : ∀ r s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), face r.first
        ⊆ C₀ → incidence r s ≠ 0 → G r s = W (bf r) (bf s))
    (hflat : ∀ r s : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), face
        r.first ⊆ C₀ → incidence r s ≠ 0 → restFaces r = restFaces s →
      G r s = 0)
    (p : ι → X) (hp : ∀ (g : ι) (f : (EndingFlag (fun r s => face r ⊂ face s)
        (fun s => ¬face s ⊆ C) 3)), f.deg = 1 → face f.first = face g ∩ C →
      f.last = g → p g = bf f)
    (hC₀ : C₀ ⊆ C) {g : ι → ι → A} (hg : IsStepValue C₀ G g) (k : ℕ) {b t : ℕ → ι}
    (hbC : ∀ i, ¬face (b i) ⊆ C) (hne : ∀ i, (face (b i) ∩ C).Nonempty)
    (ht : ∀ i, face (t i) ∩ C ⊆ C₀) (hbt : ∀ i, face (b i) ⊂ face (t i))
    (hbt' : ∀ i, face (b i) ⊂ face (t (i + 1))) :
    windingSum g k b t =
      -∑ i ∈ Finset.range k, (W (p (b i)) (p (t i)) - W (p (b i)) (p (t (i + 1)))) := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hirr : ∀ a, ¬face a ⊂ face a := fun a => lt_irrefl (face a)
  have hpair : ∀ c T, face c ⊂ face T → ¬face T ⊆ C →
      ∃ (f : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)) (hf : f.deg = 1),
          f.seq hf = ![c, T] ∧ f.first = c ∧ f.last = T :=
    fun c T hcT hT => by
    obtain ⟨f, hf, e⟩ := exists_seq_eq (lt := fun r s => face r ⊂ face s)
      (q := fun s => ¬face s ⊆ C) (m := 3) (k := 1) (by norm_num) (f := ![c, T])
      (isFlagFor_iff_liftFun.2 fun i j h => by fin_cases i <;> fin_cases j <;> simp_all) (by simpa)
    exact ⟨f, hf, e, by rw [← f.seq_zero hf, e]; rfl, by rw [← f.seq_last hf, e]; rfl⟩
  have htriple : ∀ c B T, face c ⊂ face B → face B ⊂ face T → ¬face T ⊆ C →
      ∃ (f : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3)) (hf : f.deg = 2),
          f.seq hf = ![c, B, T] := fun c B T hcB hBT hT =>
    exists_seq_eq (lt := fun r s => face r ⊂ face s) (q := fun s => ¬face s ⊆ C) (m := 3) (k := 2)
      (by norm_num) (f := ![c, B, T]) (isFlagFor_iff_liftFun.2 fun i j h => by
        fin_cases i <;> fin_cases j <;> simp_all [hcB.trans hBT]) (by simpa)
  -- on one step
  have key : ∀ B T, ¬face B ⊆ C → (face B ∩ C).Nonempty → face B ⊂ face T → face T ∩ C ⊆ C₀ →
      g B T = -W (p B) (p T) := fun B T hB hBne hBT hT => by
    have hTC : ¬face T ⊆ C := fun e => hB (hBT.subset.trans e)
    obtain ⟨c, hc⟩ := hdown B _ Finset.inter_subset_left hBne
    obtain ⟨c', hc'⟩ := hdown T _ Finset.inter_subset_left
      (hBne.mono (Finset.inter_subset_inter_right hBT.subset))
    have hcB : face c ⊂ face B := Finset.inter_subset_left.ssubset_of_ne
      (fun e => hB (Finset.inter_eq_left.1 e)) |> (hc.symm ▸ ·)
    have hcT : face c' ⊂ face T := Finset.inter_subset_left.ssubset_of_ne
      (fun e => hTC (Finset.inter_eq_left.1 e)) |> (hc'.symm ▸ ·)
    have hcc' : face c ⊆ face c' := by
      rw [hc, hc']; exact Finset.inter_subset_inter_right hBT.subset
    have hc'C : face c' ⊆ C := hc'.symm ▸ Finset.inter_subset_right
    have hcC₀ : face c ⊆ C₀ := hcc'.trans (hc'.symm ▸ hT)
    obtain ⟨fB, hfB, eB, fB₀, fB₁⟩ := hpair c B hcB hB
    obtain ⟨fT, hfT, eT, fT₀, fT₁⟩ := hpair c T (hcB.trans hBT) hTC
    obtain ⟨fT', hfT', eT', fT'₀, fT'₁⟩ := hpair c' T hcT hTC
    obtain ⟨s, hs, es⟩ := htriple c B T hcB hBT hTC
    have hsl : s.last = T := by rw [← s.seq_last hs, es]; rfl
    have hsf : s.first = c := by rw [← s.seq_zero hs, es]; rfl
    have hin : ∀ f : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3), face
        f.last ⊆ face T → In (bf f) T := fun f hf => hIn f T hf
    have hi₁ : In (bf fT) T := hin fT (by rw [fT₁])
    have hi₂ : In (bf fB) T := hin fB (by rw [fB₁]; exact hBT.subset)
    have hi₃ : In (bf s) T := hin s (by rw [hsl])
    have hi₄ : In (bf fT') T := hin fT' (by rw [fT'₁])
    have hnB : incidence fB s ≠ 0 := incidence_ne_zero (j := 2)
      (incidence_eq_neg_one_pow hirr hfB hs 2 (by rw [eB, es]; funext i; fin_cases i <;> rfl))
    have hnT : incidence fT s ≠ 0 := incidence_ne_zero (j := 1)
      (incidence_eq_neg_one_pow hirr hfT hs 1 (by rw [eT, es]; funext i; fin_cases i <;> rfl))
    have hs₁ : s.seq hs 1 = B := by rw [es]; rfl
    have hstep := hg s fB fT hs (by rwa [hsf]) (by rwa [hs₁]) hnB hnT (by rw [hs₁, fB₁])
      (by rw [fT₀, hsf]) (by rw [fT₁, hsl])
    rw [hs₁, hsl, hGW _ _ (by rwa [fT₀]) hnT, hGW _ _ (by rwa [fB₀]) hnB,
      ← hadd _ _ _ _ hi₁ hi₂ hi₃, add_sub_cancel_right] at hstep
    have hflat' : W (bf fT) (bf fT') = 0 := by
      rcases hcc'.eq_or_ssubset with e | e
      · have e₁ := hp T fT hfT (by rw [fT₀, e, hc']) fT₁
        have e₂ := hp T fT' hfT' (by rw [fT'₀, hc']) fT'₁
        rw [← e₁, ← e₂]
        have hi : In (p T) T := e₂ ▸ hi₄
        simpa using hadd _ _ _ _ hi hi hi
      · obtain ⟨s', hs', es'⟩ := htriple c c' T e hcT hTC
        have hi₅ : In (bf s') T := hin s' (by rw [← s'.seq_last hs', es']; rfl)
        have hrest : ∀ (f : (EndingFlag (fun r s => face r ⊂ face s) (fun s => ¬face s ⊆ C) 3))
            (hf : f.deg = 1) (d : ι), face d ⊆ C → f.seq hf = ![d, T] →
            restFaces f = restFaces s' := fun f hf d hd ef => by
          ext G'
          rw [mem_restFaces hf, mem_restFaces hs', ef, es']
          constructor <;> rintro ⟨⟨l, rfl⟩, h'⟩ <;> refine ⟨?_, h'⟩ <;> fin_cases l
          exacts [absurd hd h', ⟨2, rfl⟩, absurd (hcC₀.trans hC₀) h', absurd hc'C h', ⟨1, rfl⟩]
        have hn₁ : incidence fT s' ≠ 0 := incidence_ne_zero (j := 1)
          (incidence_eq_neg_one_pow hirr hfT hs' 1 (by rw [eT, es']; funext i; fin_cases i <;> rfl))
        have hn₀ : incidence fT' s' ≠ 0 := incidence_ne_zero (j := 0)
          (incidence_eq_neg_one_pow hirr hfT' hs' 0
            (by rw [eT', es']; funext i; fin_cases i <;> rfl))
        have h₁ : W (bf fT) (bf s') = 0 := (hGW _ _ (by rwa [fT₀]) hn₁).symm.trans
          (hflat _ _ (by rwa [fT₀]) hn₁ (hrest fT hfT c (hcC₀.trans hC₀) eT))
        have h₀ : W (bf fT') (bf s') = 0 :=
          (hGW _ _ (by rw [fT'₀]; exact hc'.symm ▸ hT) hn₀).symm.trans
          (hflat _ _ (by rw [fT'₀]; exact hc'.symm ▸ hT) hn₀ (hrest fT' hfT' c' hc'C eT'))
        have h₂ := hadd _ _ _ _ hi₁ hi₅ hi₁
        have h₃ := hadd _ _ _ _ hi₄ hi₅ hi₄
        have h₄ := hadd _ _ _ _ hi₄ hi₄ hi₄
        rw [← hadd _ _ _ _ hi₁ hi₅ hi₄, h₁, zero_add]
        rw [h₀, zero_add] at h₃
        exact h₃.trans (by simpa using h₄)
    rw [hp B fB hfB (by rw [fB₀, hc]) fB₁, hp T fT' hfT' (by rw [fT'₀, hc']) fT'₁, ← hstep]
    exact eq_neg_of_add_eq_zero_left ((hadd _ _ _ _ hi₁ hi₂ hi₄).trans hflat')
  rw [windingSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key _ _ (hbC i) (hne i) (hbt i) (ht i), key _ _ (hbC i) (hne i) (hbt' i) (ht (i + 1))]
  abel

end EndingFlag

namespace SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [Nonempty M] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C C₀ : Finset (Fin T.numVertices)}

open Classical in
/-- When the circles of a tube of a link tend to a component of the subcomplex, some dual cycle
at the component is twisted by every step value of the linking values between points of the flags,
at each parameter that is not a zero of that component of the link. -/
theorem IsFlagSubdivision.exists_windingSum_exponentChar_ne_one [T2Space M]
    (h : T.IsFlagSubdivision T' F)
    (hor : IsOrientableManifold 3 M) (hb₀ : manifoldBoundary 3 M = ∅)
    (hC : ∀ s ∈ T.complex.faces, s ⊆ C → s.card ≤ 2) (hC₀ : C₀ ⊆ C)
    (hclosed : ∀ s ∈ T.complex.faces, s ⊆ C → (s ∩ C₀).Nonempty → s ⊆ C₀)
    {L : Link} (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ)
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    {θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (∀ t, (γ t : M) ∈ T.simplex s) → ∀ i, W x y i =
        -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) + θ y i - θ x i)
    (bf : (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3) →
        ↥(T.simplex C)ᶜ) (hbf : ∀ f, (bf f : M) ∈ T.simplex f.last.1)
    {G : (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3) →
        (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3) → Fin
          L.numComponents → ℤ}
    (hGW : ∀ r s, r.first.1 ⊆ C₀ → EndingFlag.incidence r s ≠ 0 → G r s = W (bf r) (bf s))
    (hflat : ∀ r s, r.first.1 ⊆ C₀ → EndingFlag.incidence r s ≠ 0 →
      EndingFlag.restFaces (face := fun s : {s // s ∈ T.complex.faces} => s.1) r =
        EndingFlag.restFaces (face := fun s : {s // s ∈ T.complex.faces} => s.1) s → G r s = 0)
    {κ : Type} {k : κ → ℕ} {τ : κ → ℕ → Finset (Fin T.numVertices)}
    (hgen : ∀ k₀ τ₀, IsDualCycle T.complex.faces C k₀ τ₀ → ∃ l, k l = k₀ ∧ τ l = τ₀)
    {b t : κ → ℕ → {s // s ∈ T.complex.faces}} (hb : ∀ l i, (b l i).1 = τ l i ∩ τ l (i + 1))
    (ht : ∀ l i, (t l i).1 = τ l i)
    {τL : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hτ : L.IsOpenTubeFamily τL)
    (j : Fin L.numComponents) (γ : C(ℝ × ℝ, M)) (hγ₀ : ∀ t, γ (0, t) ∈ T.simplex C₀)
    (hγ : ∀ r t : ℝ, 0 < r →
      ∀ hx : toSphereThree (τL j (0, (r : ℂ) * unitPoint t)) ∈ L.sphereImageᶜ,
      (e ⟨_, hx⟩ : M) = γ (r, t))
    {u : Fin L.numComponents → ℂ} (hu : Complex.exp (2 * u j) ≠ 1) :
    ∃ q, τ q 0 ∩ C ⊆ C₀ ∧ ∀ g, EndingFlag.IsStepValue
      (face := fun s : {s // s ∈ T.complex.faces} => s.1) C₀ G g →
        exponentChar u (EndingFlag.windingSum g (k q) (b q) (t q)) ≠ 1 := by
  let P : Finset (Fin T.numVertices) → (EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂
      s.1) (fun s => ¬s.1 ⊆ C) 3) → Prop := fun g f =>
    f.deg = 1 ∧ f.first.1 = g ∩ C ∧ f.last.1 = g
  let pt : Finset (Fin T.numVertices) → ↥(T.simplex C)ᶜ := fun g =>
    if hg : ∃ f, P g f then bf hg.choose else e L.farPoint
  have hP : ∀ {g f}, P g f → pt g = bf f := fun {g f} hf => by
    have hex : ∃ f, P g f := ⟨f, hf⟩
    simp only [pt, dif_pos hex]
    obtain ⟨h₁, h₂, h₃⟩ := hex.choose_spec
    refine congrArg bf (EndingFlag.ext_seq h₁ hf.1 (funext fun i => ?_))
    fin_cases i
    · exact (EndingFlag.seq_zero _ h₁).trans
        ((Subtype.ext (h₂.trans hf.2.1.symm)).trans (EndingFlag.seq_zero _ hf.1).symm)
    · exact (EndingFlag.seq_last _ h₁).trans
        ((Subtype.ext (h₃.trans hf.2.2.symm)).trans (EndingFlag.seq_last _ hf.1).symm)
  have hpt : ∀ g, IsMiddleFace T.complex.faces C g → (pt g : M) ∈ T.simplex g := fun g hg => by
    have : IsTrans {s // s ∈ T.complex.faces} fun r s => r.1 ⊂ s.1 :=
      ⟨fun _ _ _ h h' => h.trans h'⟩
    have hgC : g ∩ C ∈ T.complex.faces :=
      (T.complex.isRelLowerSet_faces hg.mem).2 Finset.inter_subset_left hg.inter_nonempty
    obtain ⟨f, hf, ef⟩ := EndingFlag.exists_seq_eq
      (lt := fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (q := fun s => ¬s.1 ⊆ C) (m := 3)
      (k := 1) (by norm_num) (f := ![⟨_, hgC⟩, ⟨g, hg.mem⟩])
      (isFlagFor_iff_liftFun.2 fun i i' h => by
        fin_cases i <;> fin_cases i' <;> simp_all
        exact Finset.inter_subset_left.ssubset_of_ne fun e =>
          hg.not_subset (Finset.inter_eq_left.1 e))
      (by simpa using hg.not_subset)
    have hl : f.last.1 = g := by rw [← f.seq_last hf, ef]; rfl
    rw [hP (f := f) ⟨hf, by rw [← f.seq_zero hf, ef]; rfl, hl⟩]
    have := hbf f
    rwa [hl] at this
  obtain ⟨k₀, τ₀, hτ₀, hτC, hne⟩ := h.exists_dualCycle_exponentChar_ne_one_of_tube hor hb₀ hC hC₀
    hclosed e hW pt hpt hτ j γ hγ₀ hγ hu
  obtain ⟨q, hk, hτq⟩ := hgen k₀ τ₀ hτ₀
  subst hk hτq
  refine ⟨q, hτC 0, fun g hg => ?_⟩
  have hwin := hg.windingSum_eq
    (fun s A hA hA' => ⟨⟨A, (T.complex.isRelLowerSet_faces s.2).2 hA hA'⟩, rfl⟩)
    bf (fun x s => (x : M) ∈ T.simplex s.1)
    (fun f g hfg => (Triangulation.mem_simplex_iff_weights _).2
      (closedSimplex_mono hfg ((Triangulation.mem_simplex_iff_weights _).1 (hbf f)))) W
    (fun x y z s => linkingValues_add hW s.2) hGW hflat (fun s => pt s.1)
    (fun g' f hf h₁ h₂ => hP ⟨hf, h₁, congrArg Subtype.val h₂⟩) hC₀ (k q) (b := b q) (t := t q)
    (fun i => hb q i ▸ (hτ₀.wall i).1.not_subset) (fun i => hb q i ▸ (hτ₀.wall i).1.inter_nonempty)
    (fun i => ht q i ▸ hτC i)
    (fun i => by
      rw [hb, ht]
      refine Finset.inter_subset_left.ssubset_of_ne fun e' => ?_
      have := (hτ₀.wall i).2
      rw [e', (hτ₀.tet i).2] at this
      omega)
    fun i => by
      rw [hb, ht]
      refine Finset.inter_subset_right.ssubset_of_ne fun e' => ?_
      have := (hτ₀.wall i).2
      rw [e', (hτ₀.tet (i + 1)).2] at this
      omega
  have hshift : cycleSum (fun g g' => W (pt g) (pt g')) (k q) (τ q) = ∑ i ∈ Finset.range (k q),
      (W (pt (b q i).1) (pt (t q i).1) - W (pt (b q i).1) (pt (t q (i + 1)).1)) := by
    simp only [cycleSum, hb, ht]
    set φ := fun i => W (pt (τ q i ∩ τ q (i + 1))) (pt (τ q i)) -
      W (pt (τ q i ∩ τ q (i + 1))) (pt (τ q (i + 1)))
    show ∑ i ∈ Finset.range (k q), φ (i + 1) = ∑ i ∈ Finset.range (k q), φ i
    have hper : φ (k q) = φ 0 := by
      have h0 := hτ₀.periodic 0
      have h1 := hτ₀.periodic 1
      simp only [zero_add] at h0
      rw [add_comm] at h1
      simp only [φ, h0, h1]
    have h₁ := Finset.sum_range_succ φ (k q)
    rw [Finset.sum_range_succ', hper] at h₁
    exact add_right_cancel h₁
  rw [hwin, ← hshift, AddChar.map_neg_eq_inv]
  exact inv_ne_one.2 hne

end SmoothTriangulation

end Canon

end
