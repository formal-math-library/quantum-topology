import Canon.Bridge.Proofs.Kirby.Assembly
import Canon.Lemmas.Knot.LinkUnion
import Canon.Lemmas.Lyubashenko.CTangleCap
import Canon.Lemmas.Tangle.Coloured.NoCircles
import Canon.Lemmas.Tangle.FramedLinking
import Canon.Lyubashenko.Proofs.ClassDiagram

/-!
# Every framed link of the sphere has a cut tangle, once closed classes are opened

A framed link of space is pushed into a box, where it is a closed framed tangle.  When the class
of that tangle is a circle-free tangle with one colour on each pair of its ends behind `k` little
arcs, its circles correspond to the pairs, so `k` is the number of components and the tangle is
cut out of a link equivalent to the given one.

## Main results

* `Knot.FramedLink.exists_equivalent_circleFramedLink`
* `Lyubashenko.eq_of_isMember_cutCups_comp`
* `Lyubashenko.exists_presentsSphereLink_isCutTangle_of_opening`
-/

noncomputable section

open scoped Manifold ContDiff Real
open Metric Set CategoryTheory MonoidalCategory

namespace Knot.FramedLink

variable {n : ℕ}

/-- A framed link of space is equivalent to the closed curves of a framed tangle. -/
theorem exists_equivalent_circleFramedLink (K : FramedLink (ℝ × ℝ × ℝ) n) :
    ∃ P : FramedTangleB 0 n, K.Equivalent P.circleFramedLink := by
  obtain ⟨R, hR0, hR⟩ := K.toLink.exists_forall_norm_le
  set s : ℝ := (4 * R)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  set p : ℝ × ℝ × ℝ := (1 / 2, 0, 1 / 2)
  set a : ℝ → ℝ := fun u => 1 - u + u * s
  have ha : ∀ u ∈ Icc (0 : ℝ) 1, a u ≠ 0 := fun u hu => by
    simp only [a]
    rcases eq_or_lt_of_le hu.2 with h | h
    · subst h; simp [hs0.ne']
    · nlinarith [mul_nonneg hu.1 hs0.le]
  set Γ : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ := fun u i t => a u • K.toFun i t + u • p
  have hd : ∀ u i t, HasDerivAt (Γ u i) (a u • deriv (K.toFun i) t) t := fun u i t =>
    ((((K.toLink.contDiff i).differentiable (by simp) t).hasDerivAt).const_smul (a u)).add_const _
  have hper : ∀ u i, Function.Periodic (Γ u i) (2 * π) := fun u i t => by
    simp only [Γ, K.toLink.periodic i t]
  have hde : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, deriv (Γ u i) t ≠ 0 := fun u hu i t => by
    rw [(hd u i t).deriv]
    exact smul_ne_zero (ha u hu) (K.toLink.deriv_ne_zero i t)
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j x y, Γ u i x = Γ u j y →
      i = j ∧ ∃ k : ℤ, x - y = k * (2 * π) := fun u hu i j x y h =>
    K.toLink.injective (smul_right_injective (ℝ × ℝ × ℝ) (ha u hu) (add_right_cancel h))
  have hnt : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t (c : ℝ), K.framing i t ≠ c • deriv (Γ u i) t :=
    fun u _ i t c => by
      rw [(hd u i t).deriv, smul_smul]
      exact K.not_tangent i t _
  have hΓ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 i q.2 := fun i =>
    (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)).smul
      ((K.toLink.contDiff i).comp contDiff_snd)).add (contDiff_fst.smul contDiff_const)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let K' := ofContDiff (Γ 1) K.framing
    (fun i => (hΓ i).comp (contDiff_const.prodMk contDiff_id)) (hper 1) (hde 1 h1) (hinj 1 h1)
    K.contDiff_framing K.periodic_framing (hnt 1 h1)
  have hiso : K.IsotopicB K' := isotopic_of_family K K' Γ (fun _ => K.framing) hΓ
    (fun i => (K.contDiff_framing i).comp contDiff_snd) (fun u _ => hper u) hde hinj
    (fun _ _ => K.periodic_framing) hnt (fun i t => by simp [Γ, a]) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl
  have hbox : ∀ i t, K'.toFun i t ∈ TangleB.openBox 1 1 := fun i t => by
    have h := (norm_smul_le s (K.toFun i t)).trans
      (mul_le_mul_of_nonneg_left (hR i t) (norm_nonneg s))
    have e : ‖s‖ * R = 1 / 4 := by
      rw [Real.norm_of_nonneg hs0.le, hs]; field_simp
    rw [e] at h
    have hx := (norm_fst_le (s • K.toFun i t)).trans h
    have hyz := (norm_snd_le (s • K.toFun i t)).trans h
    have hy := (norm_fst_le (s • K.toFun i t).2).trans hyz
    have hz := (norm_snd_le (s • K.toFun i t).2).trans hyz
    simp only [Real.norm_eq_abs, abs_le] at hx hy hz
    have eK : K'.toFun i t = s • K.toFun i t + p := by simp [K', Γ, a]
    rw [eK]
    simp only [TangleB.openBox, p, mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]
  refine ⟨FramedTangleB.ofFramedLink 1 1 one_pos one_pos K' hbox, ?_⟩
  refine (hiso.trans (IsotopicB.of_eq (ext' (fun i t => ?_) fun i t => ?_))).equivalent
  · show K'.toFun i t = K'.toFun i (2 * π * (t / (2 * π)))
    rw [mul_div_cancel₀ t (by positivity : (2 * π : ℝ) ≠ 0)]
  · show K'.framing i t = K'.framing i (2 * π * (t / (2 * π)))
    rw [mul_div_cancel₀ t (by positivity : (2 * π : ℝ) ≠ 0)]

/-- A framed link equivalent to one that presents a link of the sphere presents it too. -/
theorem PresentsSphereLink.of_equivalent {K K₀ : FramedLink (ℝ × ℝ × ℝ) n}
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : K₀.PresentsSphereLink L) (he : K₀.Equivalent K) : K.PresentsSphereLink L := by
  set K' := K.mapLinear TangleB.tripleOfEuclid.symm
  have e : ∀ q : ℝ × ℝ × ℝ, TangleB.tripleOfEuclid.symm q = !₂[q.1, q.2.1, q.2.2] := fun q =>
    TangleB.tripleOfEuclid.injective (by
      rw [ContinuousLinearEquiv.apply_symm_apply, TangleB.tripleOfEuclid_vec])
  have hu : (K₀.mapLinear TangleB.tripleOfEuclid.symm).toPeriodOneFramed.IsIsotopicUnoriented
      K'.toPeriodOneFramed := ⟨fun _ => false, by
    rw [Canon.SpatialFramedLink.reverseComponents_false]
    exact (he.mapLinear TangleB.tripleOfEuclid.symm).isIsotopic_toPeriodOneFramed⟩
  have hL := h.exists_isotopicB.trans
    ((IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere _ (Equiv.refl (Fin n))).1 hu)
  rw [IntFramedLink.ofPeriodOne_toPeriodOneFramed] at hL
  exact ⟨K', fun i => K'.toPeriodOneFramed.framingNumber i, fun i t => e _, fun i t => e _,
    fun i => (isSelfLinkingNumber_iff_framingNumber _).2 (framingNumber_component _ i), hL.symm⟩

end Knot.FramedLink

namespace TangleB

/-- A tensor product of tangles without closed components has none itself. -/
theorem IsTensor.circles_eq_zero_of_factors {a₁ a₂ a c : ℕ} {T₁ : TangleB a₁ 0}
    {T₂ : TangleB a₂ 0} {T : TangleB a c} (h : IsTensor T₁ T₂ T) : c = 0 := by
  classical
  by_contra hc
  obtain ⟨j⟩ : Nonempty (Fin c) := ⟨⟨0, Nat.pos_of_ne_zero hc⟩⟩
  have hκ := T.isColouring_decide_mem_range_circle j
  have hp := T.circle_mem_carrier j 0
  rw [h.carrier_eq] at hp
  rcases hp with hp | ⟨q, hq, e⟩
  · have h0 := (h.isColouring_left hκ).eq_false_of_arc_zero (fun i => decide_eq_false <| by
      have hz := (T₁.arc_zero_mem i).2.2.2
      have hm : T₁.arc i 0 ∈ T.carrier := by
        rw [h.carrier_eq]; exact Or.inl (T₁.arc_mem_carrier i (left_mem_Icc.2 zero_le_one))
      exact T.notMem_range_circle j hm (by rwa [h.2.1])) _ hp
    simp at h0
  · have h0 := (h.isColouring_right hκ).eq_false_of_arc_zero (fun i => decide_eq_false <| by
      have hz := (T₂.arc_zero_mem i).2.2.2
      have hm : T₂.arc i 0 + (T₁.width, 0, 0) ∈ T.carrier := by
        rw [h.carrier_eq]
        exact Or.inr ⟨_, T₂.arc_mem_carrier i (left_mem_Icc.2 zero_le_one), rfl⟩
      exact T.notMem_range_circle j hm (by simpa [h.2.1, h.1] using hz)) _ hq
    simp [e] at h0

/-- Every closed component of a closed product of tangles without closed components passes an
end point that the factors share. -/
theorem IsProduct.exists_faceEnd_mem_circle {a₁ a₂ c : ℕ} {T₁ : TangleB a₁ 0}
    {T₂ : TangleB a₂ 0} {T : TangleB 0 c} (h : IsProduct T₁ T₂ T) (j : Fin c) :
    ∃ e ∈ T₂.faceEnds true, T₂.endPoint e ∈ range (T.circle j) := by
  classical
  by_contra hne
  push Not at hne
  have hκ := T.isColouring_decide_mem_range_circle j
  have hnil : ∀ (κ : ℝ × ℝ × ℝ → Bool) top, T.ptWord κ top = [] := fun κ top => by
    simp [ptWord, show T.faceEnds top = [] from List.eq_nil_iff_forall_not_mem.2
      fun e _ => e.1.elim0]
  have h₂ : ∀ top, ∀ e ∈ T₂.faceEnds top, decide (T₂.endPoint e ∈ range (T.circle j)) = false := by
    intro top
    cases top
    · intro e he
      have h0 := hnil (fun p => decide (p ∈ range (T.circle j))) false
      rw [h.ptWord_bot, ptWord, List.map_eq_nil_iff] at h0
      simp [h0] at he
    · exact fun e he => decide_eq_false (hne e he)
  have hlow := IsColouring.eq_false_of_faceEnds (h.isColouring_lower hκ) h₂
  have hup : ∀ p ∈ T₁.carrier, decide (p + (0, 0, T₂.height) ∈ range (T.circle j)) = false :=
    IsColouring.eq_false_of_faceEnds (h.isColouring_upper hκ) fun top => by
      cases top
      · refine (map_fst_ptWord_eq_iff T₁
          (fun p => decide (p + (0, 0, T₂.height) ∈ range (T.circle j))) (fun _ => false) false).1 ?_
        rw [h.ptWord_mid (fun p => decide (p ∈ range (T.circle j))),
          h.ptWord_mid fun _ => false]
        exact (map_fst_ptWord_eq_iff _ _ _ _).2 (h₂ true)
      · intro e he
        have h0 := hnil (fun p => decide (p ∈ range (T.circle j))) true
        rw [h.ptWord_top, ptWord, List.map_eq_nil_iff] at h0
        simp [h0] at he
  have hp := T.circle_mem_carrier j 0
  rw [h.carrier_eq] at hp
  rcases hp with hp | ⟨q, hq, e⟩
  · simpa using hlow _ hp
  · simpa [e] using hup q hq

namespace FramedHom

/-- A tensor product of classes without closed components has none itself. -/
theorem Stacking.noCircles_tensor_of (G : Stacking) {u v w z : List Bool} {f : FramedHom u v}
    {g : FramedHom w z} (hf : f.NoCircles) (hg : g.NoCircles) : (G.tensor f g).NoCircles := by
  obtain ⟨a₁, c₁, a₂, c₂, a, c, S₀, T₀, U₀, hS, hT, hU, hP⟩ := (G.isTensor_iff f g _).2 rfl
  obtain ⟨a', S', hS'⟩ := hf
  obtain ⟨a'', T', hT'⟩ := hg
  obtain ⟨rfl, rfl⟩ := hS'.components hS
  obtain ⟨rfl, rfl⟩ := hT'.components hT
  obtain rfl := hP.1.circles_eq_zero_of_factors
  exact ⟨a, U₀, hU⟩

end FramedHom

end TangleB

namespace Lyubashenko

/-- The little arcs have no closed component. -/
theorem noCircles_cutCups : ∀ m, TangleB.FramedHom.NoCircles (cutCups m)
  | 0 => ⟨_, _, TangleB.FramedHom.isClassOf_mk _ _⟩
  | m + 1 => by
    have h := TangleB.FramedHom.stacking.noCircles_tensor_of
      (f := TangleB.FramedHom.cup false) ⟨_, _, TangleB.FramedHom.isClassOf_mk _ _⟩
      (noCircles_cutCups m)
    exact (congrArg TangleB.FramedHom.NoCircles (Category.id_comp (X := TangleB.FT.of [])
      (Y := TangleB.FT.of _) (TangleB.FramedHom.stacking.tensor (u := [])
        (TangleB.FramedHom.cup false) (cutCups m)))).mpr h

/-- The little arcs admit only colourings that are constant on each of them. -/
theorem exists_eq_map_of_admits_cutCups {S : Type*} [Nonempty S] : ∀ (m : ℕ) {β : List S},
    TangleB.FramedHom.Admits (cutCups m) ([] : List S) β →
      ∃ x : Fin m → S, β = (endLabels m).map x
  | 0, β, h => ⟨Fin.elim0, by
    rw [← ((TangleB.FramedHom.admits_strands_iff _).1 h).1]; simp [endLabels]⟩
  | m + 1, β, h => by
    obtain ⟨β', h', h⟩ := (TangleB.FramedHom.stacking.admits_comp_iff _ _).1 h
    obtain rfl := ((TangleB.FramedHom.admits_strands_iff _).1 h').1
    obtain ⟨α₁, α₂, β₁, β₂, hα, rfl, hc, hrest⟩ :=
      (TangleB.FramedHom.stacking.admits_tensor_iff _ _).1 h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hα.symm
    obtain ⟨y, -, rfl⟩ := (TangleB.admits_cup_iff false).1
      ((TangleB.FramedHom.isClassOf_mk (FramedTangleB.cup false) _).admits_iff.1 hc)
    obtain ⟨x, rfl⟩ := exists_eq_map_of_admits_cutCups m hrest
    exact ⟨Fin.cons y x, by
      simp [endLabels, List.finRange_succ, List.flatMap_map, List.map_flatMap]⟩

/-- Behind little arcs, the closed components of a tangle whose strings join the two ends of each
pair correspond to the arcs. -/
theorem eq_of_isMember_cutCups_comp {k c : ℕ} {g : TangleB.FT.of (cutWord k) ⟶ TangleB.FT.of []}
    (hn : TangleB.FramedHom.NoCircles g)
    (hA : TangleB.FramedHom.Admits g ((endLabels k).map Fin.val) ([] : List ℕ))
    {W : FramedTangleB 0 c} (hW : TangleB.FT.IsMember (cutCups k ≫ g) W) : c = k := by
  classical
  obtain ⟨a₁, c₁, a₂, c₂, a, c', S, T, P, hS, hT, hP', hP⟩ :=
    (TangleB.FramedHom.isComp_iff (cutCups k) g (cutCups k ≫ g)).2 rfl
  obtain ⟨rfl, rfl⟩ := TangleB.FramedHom.IsClassOf.components hP' hW
  obtain ⟨_, S₀, hS₀⟩ := noCircles_cutCups k
  obtain ⟨rfl, rfl⟩ := hS₀.components hS
  obtain ⟨_, T₀, hT₀⟩ := hn
  obtain ⟨rfl, rfl⟩ := hT₀.components hT
  rcases k with _ | n
  · by_contra hc
    obtain ⟨e, he, -⟩ := hP.1.exists_faceEnd_mem_circle ⟨0, Nat.pos_of_ne_zero hc⟩
    obtain ⟨κ, -, -, hκ⟩ := hS.admits_iff.1 (admits_cutCups (S := Bool) 0 Fin.elim0)
    simp [endLabels, TangleB.ptWord] at hκ
    simp [hκ] at he
  have hAS := hS.admits_iff.1 (admits_cutCups (n + 1) (_root_.id : Fin (n + 1) → Fin (n + 1)))
  have hAT : T.toTangleB.Admits ((endLabels (n + 1)).map _root_.id) ([] : List (Fin (n + 1))) := by
    refine hT.admits_iff.1 (?_ : TangleB.FramedHom.Admits g _ _)
    have h := hA.map (Fin.ofNat (n + 1))
    simpa [List.map_map, Function.comp_def] using h
  obtain ⟨κ₂, hc₂, -, hκ₂⟩ := hAS
  obtain ⟨κ₁, hc₁, hmid, -⟩ := hAT
  obtain ⟨κ, hκ, hκk, -⟩ := hP.1.exists_isColouring hc₁ hc₂ (hmid.trans hκ₂.symm)
  have key : ∀ e j, S.endPoint e ∈ range (P.circle j) → κ₂ (S.endPoint e) = κ (P.circle j 0) := by
    rintro e j ⟨t, ht⟩
    rw [← hκk _ (S.endPoint_mem_carrier' e), ← ht]
    exact hκ.2 j t
  have hbij : Function.Bijective fun j => κ (P.circle j 0) := by
    refine ⟨fun j j' hj => ?_, fun i => ?_⟩
    · obtain ⟨e, he, hj₁⟩ := hP.1.exists_faceEnd_mem_circle j
      obtain ⟨e', he', hj'⟩ := hP.1.exists_faceEnd_mem_circle j'
      have hb : ((S.toTangleB.ptWord (fun p => decide (p ∈ range (P.circle j))) false).map
          Prod.fst) = [] := by
        rw [← hP.1.ptWord_bot fun p => decide (p ∈ range (P.circle j))]
        simp [TangleB.ptWord, show P.toTangleB.faceEnds false = [] from
          List.eq_nil_iff_forall_not_mem.2 fun e _ => e.1.elim0]
      obtain ⟨x, hx⟩ := exists_eq_map_of_admits_cutCups (n + 1) (hS.admits_iff.2
        (⟨_, hP.1.isColouring_lower (P.toTangleB.isColouring_decide_mem_range_circle j), hb, rfl⟩ :
          S.toTangleB.Admits ([] : List Bool)
            ((S.toTangleB.ptWord (fun p => decide (p ∈ range (P.circle j))) true).map Prod.fst)))
      simp only [List.map_id] at hκ₂
      rw [← hκ₂, TangleB.ptWord, TangleB.ptWord, List.map_map, List.map_map, List.map_map,
        List.map_inj_left] at hx
      have h1 := hx e he
      have h2 := hx e' he'
      simp only [Function.comp_apply] at h1 h2
      rw [key e j hj₁] at h1
      rw [key e' j' hj', show κ (P.circle j' 0) = κ (P.circle j 0) from hj.symm, ← h1,
        decide_eq_true hj₁, decide_eq_true_iff] at h2
      obtain ⟨u, hu⟩ := h2
      obtain ⟨u', hu'⟩ := hj'
      rw [← P.toTangleB.circle_fract j u] at hu
      rw [← P.toTangleB.circle_fract j' u'] at hu'
      exact (P.circle_injective j j' _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ (hu.trans hu'.symm)).1
    · obtain ⟨e, he, rfl⟩ : ∃ e ∈ S.faceEnds true, κ₂ (S.endPoint e) = i := by
        have hi : i ∈ (S.toTangleB.ptWord κ₂ true).map Prod.fst := by
          rw [hκ₂]; simp [endLabels]
        simpa [TangleB.ptWord] using hi
      obtain ⟨j, hj⟩ := hP.1.exists_endPoint_mem_circle e
      exact ⟨j, (key e j hj).symm⟩
  simpa using Fintype.card_of_bijective hbij

/-- If every closed class is a circle-free tangle with one colour on each pair of ends behind
little arcs, every framed link of the sphere is presented by a link with a cut tangle. -/
theorem exists_presentsSphereLink_isCutTangle_of_opening
    (hopen : ∀ z : TangleB.FT.of [] ⟶ TangleB.FT.of [],
      ∃ (k : ℕ) (g : TangleB.FT.of (cutWord k) ⟶ TangleB.FT.of []),
        TangleB.FramedHom.NoCircles g ∧
          TangleB.FramedHom.Admits g ((endLabels k).map Fin.val) ([] : List ℕ) ∧
            cutCups k ≫ g = z)
    {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (K : Knot.FramedLink (ℝ × ℝ × ℝ) n)
      (f : TangleB.FT.of (cutWord n) ⟶ TangleB.FT.of []),
      K.PresentsSphereLink L ∧ IsCutTangle f K := by
  obtain ⟨K₀, hK₀⟩ := L.exists_presentsSphereLink
  obtain ⟨P, hP⟩ := K₀.exists_equivalent_circleFramedLink
  have hE : P.HasEnds [] [] :=
    ⟨TangleB.faceWord_of_no_arcs _ false, TangleB.faceWord_of_no_arcs _ true⟩
  obtain ⟨k, g, hn, hA, hz⟩ := hopen (TangleB.FramedHom.mk P hE)
  have hW : TangleB.FT.IsMember (cutCups k ≫ g) P := hz ▸ TangleB.FramedHom.isClassOf_mk P hE
  obtain rfl := eq_of_isMember_cutCups_comp hn hA hW
  obtain ⟨K, hK⟩ := exists_isCutTangle hn hA hW
  obtain ⟨T, hT, hTK⟩ := hK.exists_isMember_equivalent
  refine ⟨K, g, hK₀.of_equivalent ((hP.trans ?_).trans hTK), hK⟩
  exact (TangleB.FramedHom.IsClassOf.freeEndIsotopic hW hT).equivalent_circleFramedLink

end Lyubashenko

end
