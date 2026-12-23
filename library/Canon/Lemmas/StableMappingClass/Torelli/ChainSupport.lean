/-
The conjugates along triples of handles and the twists that normalise what they generate.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainClosure
import Canon.Lemmas.StableMappingClass.Torelli.MembershipChecks

/-!
# Support of the chain certificates

In genus three there is one triple of handles, and the extension along it is the identity, so
products of conjugates of the seed are members of the subgroup of the triples.  In higher genus a
program normalises that subgroup once, for each triple, its table is that of an extended
automorphism of genus three or commutes with the tables of all extended twists: by generation it
then commutes with the extension of the whole stabiliser.

## Main results

* `StableMappingClass.WordTable.program_conjugates_mem`
* `StableMappingClass.WordTable.program_mem_normalizer_triples`
-/

open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.WordTable

variable {k : ℕ}

/-- The extension along all handles changes nothing. -/
theorem ext_refl (α : MulAut (FreeGroup (Fin k ⊕ Fin k))) :
    Handles.ext (RelEmbedding.refl _) α = α := by
  have hskip : ∀ m, Handles.skip (RelEmbedding.refl _ : Fin k ↪o Fin k) m = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp [Handles.skip, ih]
  have hincl : ∀ a, Handles.incl (RelEmbedding.refl _ : Fin k ↪o Fin k) a = a := by
    intro a
    suffices Handles.incl (RelEmbedding.refl _ : Fin k ↪o Fin k) = MonoidHom.id _ from
      DFunLike.congr_fun this a
    refine FreeGroup.ext_hom _ _ fun y => ?_
    rcases y with i | i <;> simp [Handles.inclGen, hskip]
  refine (Handles.eq_ext _ (fun y => ?_) fun x hx => absurd ⟨_, rfl⟩ hx).symm
  rw [← Handles.incl_of, hincl, hincl]

/-- The program of a conjugate of the seed. -/
theorem program_conjugateWord (w : List ℕ) :
    program (withInverses blockAuts) (conjugateWord w) =
      program (withInverses blockAuts) w * seedPair.aut *
        (program (withInverses blockAuts) w)⁻¹ := by
  have h : (withInverses blockAuts).getD 20 1 = seedPair.aut := by
    rw [blockAuts, withInverses_append, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp [length_withInverses, length_twistAuts])]
    simp [length_twistAuts, withInverses]
  rw [conjugateWord, program_append, program, h, program_invWord, mul_assoc]

/-- Products of conjugates of the seed by words of `W` are in the subgroup of genus three. -/
theorem program_conjugates_mem {W : List (List ℕ)} {ws : List (List ℕ)} (h : ∀ w ∈ ws, w ∈ W) :
    program (withInverses blockAuts) (ws.map conjugateWord).flatten ∈
      Handles.triples 3 (conjugateSet W) := by
  induction ws with
  | nil => exact one_mem _
  | cons w ws ih =>
    rw [List.map_cons, List.flatten_cons, program_append]
    refine mul_mem ?_ (ih fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [program_conjugateWord]
    have hw : program (withInverses blockAuts) w * seedPair.aut *
        (program (withInverses blockAuts) w)⁻¹ ∈ conjugateSet W :=
      ⟨_, ⟨w, h w List.mem_cons_self, rfl⟩, rfl⟩
    simpa only [ext_refl] using Handles.ext_mem_triples (RelEmbedding.refl _) hw

/-- An even place of a doubled list. -/
theorem withInverses_getD_two_mul {G : Type*} [Group G] (as bs : List (MulAut G)) {i : ℕ}
    (hi : i < as.length) : (withInverses (as ++ bs)).getD (2 * i) 1 = as[i] := by
  induction as generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    rcases i with - | i
    · simp [withInverses]
    · simpa [withInverses, show 2 * (i + 1) = 2 * i + 2 by ring] using
        ih (i := i) (by simpa using hi)

/-- The check that a table is, along `T`, that of one of the automorphisms with tables `us` or
commutes with those of all twists. -/
def checkSupport (l : ℕ) (us : List (List (List ℕ))) (T : Fin 3 ↪o Fin l)
    (t : List (List ℕ)) : Bool :=
  (us.any fun u => t == extTable T u) ||
    (twistTables 3).all fun p => comp t (extTable T p.1) == comp (extTable T p.1) t

/-- An automorphism that commutes with the extended twists commutes with the extended
stabiliser. -/
theorem commute_ext {l : ℕ} {T : Fin 3 ↪o Fin l} {φ : MulAut (FreeGroup (Fin l ⊕ Fin l))}
    (h : ∀ ψ ∈ twistAuts 3, Commute φ (Handles.ext T ψ)) {y : MulAut (FreeGroup (Fin 3 ⊕ Fin 3))}
    (hy : y ∈ wordStabilizer 3) : Commute φ (Handles.ext T y) := by
  have hle : wordStabilizer 3 ≤ (Subgroup.centralizer {φ}).comap (Handles.ext T) := by
    refine (Torelli.wordStabilizer_le_closure_neighbourExtensions (by omega)).trans
      ((Subgroup.closure_le _).2 fun ψ hψ => ?_)
    obtain ⟨U, hU, β, hβ, rfl⟩ : ∃ U, Handles.IsNeighbours U ∧
        ∃ β ∈ twistPairs.map TablePair.aut, Handles.ext U β = ψ := by
      simpa [Handles.neighbourExtensions] using hψ
    exact Subgroup.mem_centralizer_singleton_iff.2
      (h _ (List.mem_flatMap.2 ⟨U, mem_neighbourList hU, List.mem_map_of_mem hβ⟩)).symm
  exact (Subgroup.mem_centralizer_singleton_iff.1 (hle hy)).symm

/-- A supported program normalises the subgroup of the triples. -/
theorem program_mem_normalizer_triples {as : List (MulAut (FreeGroup (Fin k ⊕ Fin k)))}
    {ps : List (List (List ℕ) × List (List ℕ))} (h : Tabled k ps as) {W : List (List ℕ)}
    (h₃ : Johnson.wordTorelli 3 ≤ Handles.triples 3 (conjugateSet W)) (w : List ℕ)
    (hc : ∀ T : Fin 3 ↪o Fin k, checkSupport k (withInverseTables (twistTables 3)) T
      (programTable (2 * k) (withInverseTables ps) w) = true) :
    program (withInverses as) w ∈
      Subgroup.normalizer (Handles.triples k (conjugateSet W) : Set _) := by
  set φ := program (withInverses as) w
  have hs : ∀ T : Fin 3 ↪o Fin k, (∃ σ ∈ wordStabilizer 3, Handles.ext T σ = φ) ∨
      ∀ y ∈ wordStabilizer 3, φ * Handles.ext T y * φ⁻¹ = Handles.ext T y := by
    intro T
    have hw : Represents (gen k) (programTable (2 * k) (withInverseTables ps) w) φ.toMonoidHom :=
      represents_programTable (fun _ hi => gen_eq_one hi)
        (represents_getD h.forall₂_withInverses) w
    have hT := hc T
    simp only [checkSupport, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
      beq_iff_eq] at hT
    rcases hT with ⟨u, hu, he⟩ | hcomm
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      have hr := represents_getD (tabled_twistTables 3).forall₂_withInverses i
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr
      refine Or.inl ⟨(withInverses (twistAuts 3)).getD i 1, ?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD]
        cases hj : (withInverses (twistAuts 3))[i]? with
        | none => exact one_mem _
        | some ψ =>
          refine withInverses_blockAuts_mem ψ ?_
          rw [blockAuts, withInverses_append]
          exact List.mem_append_left _ (List.mem_of_getElem? hj)
      · exact (Represents.eq closure_range_gen hw (he ▸ represents_extTable T hr)).symm
    · refine Or.inr fun y hy => ?_
      have hφ : ∀ ψ ∈ twistAuts 3, Commute φ (Handles.ext T ψ) := by
        intro ψ hψ
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hψ
        have hi' : i < (twistTables 3).length := (tabled_twistTables 3).length_eq ▸ hi
        have hp := (List.forall₂_iff_get.1 (tabled_twistTables 3)).2 i hi' hi
        have he := hcomm _ (List.getElem_mem hi')
        have h₁ := hw.mul (represents_extTable T hp.1)
        have h₂ := (represents_extTable T hp.1).mul hw
        simp only [List.get_eq_getElem] at h₁ h₂
        rw [he] at h₁
        exact Represents.eq closure_range_gen h₁ h₂
      rw [(commute_ext hφ hy).eq, mul_inv_cancel_right]
  have hle : ∀ ψ : MulAut (FreeGroup (Fin k ⊕ Fin k)), (∀ T : Fin 3 ↪o Fin k,
      (∃ σ ∈ wordStabilizer 3, Handles.ext T σ = ψ) ∨
        ∀ y ∈ wordStabilizer 3, ψ * Handles.ext T y * ψ⁻¹ = Handles.ext T y) →
      ∀ z ∈ Handles.triples k (conjugateSet W),
        ψ * z * ψ⁻¹ ∈ Handles.triples k (conjugateSet W) := by
    intro ψ hψ z hz
    refine conj_mem_closure (fun x hx => ?_) hz
    obtain ⟨T, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
    have hyT : y ∈ Johnson.wordTorelli 3 := triples_conjugateSet_le W
      (by simpa only [ext_refl] using Handles.ext_mem_triples (RelEmbedding.refl _) hy)
    obtain ⟨y', hy', he⟩ := conj_ext_mem T (hψ T) hyT
    rw [he]
    exact Handles.map_triples_le T _ ⟨y', h₃ hy', rfl⟩
  refine Subgroup.mem_normalizer_iff.2 fun z => ⟨hle φ hs z, fun hz => ?_⟩
  have hinv := hle φ⁻¹ (fun T => ?_) _ hz
  · simpa [mul_assoc] using hinv
  rcases hs T with ⟨σ, hσ, hσ'⟩ | hcomm
  · exact Or.inl ⟨σ⁻¹, inv_mem hσ, by rw [map_inv, hσ']⟩
  · refine Or.inr fun y hy => ?_
    rw [inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul]
    exact (mul_inv_eq_iff_eq_mul.1 (hcomm y hy)).symm

end StableMappingClass.WordTable
