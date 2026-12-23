import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WordTerms

/-!
# Modules for all levels and the complex of a word

Let modules for all levels of a coloured braid word be isomorphic to the rings of the open webs. If
the maps of the letters correspond up to units, then the total complex of the modules is the complex
of the word.

## Main results

* `WebsterWilliamson.mem_levelPiece_iff`: isomorphisms respect the degrees, if they send every part
  into the corresponding part.
* `WebsterWilliamson.exists_levelEquiv`: the maps of the letters correspond up to units.
* `WebsterWilliamson.IsWordTerms.exists_equiv`: the isomorphism to the complex of the word.
-/

open Soergel Soergel.Singular

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [CommRing k] {n N : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}
  {X : Levels μ w → Type*} [∀ I, AddCommGroup (X I)] [∀ I, Module k (X I)]

/-- A linear equivalence from a complex to modules for all levels respects the degrees, if it sends
every part into the corresponding part. -/
theorem mem_levelPiece_iff {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ}
    {M : GradedBimoduleComplex k wl wr} (e : M.carrier ≃ₗ[k] ∀ I, X I)
    {P : ∀ I, ℤ → Submodule k (X I)} (hP : ∀ I, DirectSum.IsInternal (P I))
    (h : ∀ {m p b}, m ∈ M.piece p b → e m ∈ levelPiece P p b) {m : M.carrier} {p b : ℤ} :
    e m ∈ levelPiece P p b ↔ m ∈ M.piece p b := by
  refine ⟨fun hm ↦ ?_, h⟩
  let π := Internal.proj (fun q : ℤ × ℤ ↦ M.piece q.1 q.2) M.isInternal
  have hπ (q : ℤ × ℤ) (x : M.carrier) : π q x ∈ M.piece q.1 q.2 :=
    Internal.proj_mem (fun q : ℤ × ℤ ↦ M.piece q.1 q.2) M.isInternal q x
  suffices hm' : π (p, b) m = m from hm' ▸ hπ (p, b) m
  refine e.injective (funext fun I ↦ ?_)
  have h' {q : ℤ × ℤ} {x : M.carrier} (hx : x ∈ M.piece q.1 q.2) :
      e x I ∈ if I.degree = q.2 then P I (q.1 - I.shift) else ⊥ := Submodule.mem_pi.1 (h hx) I ⟨⟩
  have hm' : e m I ∈ if I.degree = b then P I (p - I.shift) else ⊥ := Submodule.mem_pi.1 hm I ⟨⟩
  by_cases hb : I.degree = b
  · subst hb
    rw [if_pos rfl] at hm'
    refine (LinearMap.congr_fun (f := (LinearMap.proj I ∘ₗ e.toLinearMap) ∘ₗ π (p, I.degree))
      (g := Internal.proj _ (hP I) (p - I.shift) ∘ₗ LinearMap.proj I ∘ₗ e.toLinearMap)
        (Internal.ext_of_isInternal _ M.isInternal fun q x hx ↦ ?_) m).trans
          (Internal.proj_of_mem _ (hP I) hm')
    have hx' := h' hx
    change e (π (p, I.degree) x) I = Internal.proj _ (hP I) (p - I.shift) (e x I)
    by_cases hq : q.2 = I.degree
    · rw [if_pos hq.symm] at hx'
      obtain hp | hp := eq_or_ne q.1 p
      · obtain rfl : (p, I.degree) = q := Prod.ext hp.symm hq.symm
        rw [Internal.proj_of_mem _ (hP I) hx']
        exact congrFun (congrArg e (Internal.proj_of_mem _ M.isInternal hx)) I
      · rw [Internal.proj_of_mem_ne _ (hP I) (by simpa using hp.symm) hx']
        refine (congrFun (congrArg e (Internal.proj_of_mem_ne _ M.isInternal
          (fun h ↦ hp (congrArg Prod.fst h).symm) hx)) I).trans ?_
        rw [map_zero, Pi.zero_apply]
    · rw [if_neg (Ne.symm hq), Submodule.mem_bot] at hx'
      rw [hx', map_zero]
      refine (congrFun (congrArg e (Internal.proj_of_mem_ne _ M.isInternal
        (fun h ↦ hq (congrArg Prod.snd h).symm) hx)) I).trans ?_
      rw [map_zero, Pi.zero_apply]
  · rw [if_neg hb, Submodule.mem_bot] at hm'
    have := h' (hπ (p, b) m)
    rw [if_neg hb, Submodule.mem_bot] at this
    rw [this, hm']

/-- The product of the units of a letter, over the levels below its own. -/
def levelUnit (c : Fin w.length → ℕ → kˣ) (I : Levels μ w) : kˣ :=
  ∏ t, if w[t].2 then ∏ i ∈ Finset.range (I t), c t i else 1

theorem levelUnit_of_isStep (c : Fin w.length → ℕ → kˣ) {t : Fin w.length} {I J : Levels μ w}
    (h : I.IsStep t J) : levelUnit c I = (if w[t].2 then c t (J t) else 1) * levelUnit c J := by
  rw [Levels.IsStep] at h
  have key (hIJ : ∀ s ≠ t, (I s : ℕ) = J s) : ∏ s ∈ Finset.univ.erase t, (if w[s].2 then
      ∏ i ∈ Finset.range (I s), c s i else 1) = ∏ s ∈ Finset.univ.erase t, if w[s].2 then
        ∏ i ∈ Finset.range (J s), c s i else 1 :=
    Finset.prod_congr rfl fun s hs ↦ by rw [hIJ s (Finset.ne_of_mem_erase hs)]
  rw [levelUnit, levelUnit, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
  split_ifs at h ⊢ with hw
  · rw [key h.2, h.1, Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range (J t), c t i), mul_assoc]
  · rw [key fun s hs ↦ (h.2 s hs).symm, one_mul, one_mul]

/-- **Modules for all levels** with maps of the letters are isomorphic to others, if the maps
correspond up to units. -/
theorem exists_levelEquiv {M : Type*} [AddCommGroup M] [Module k M] {Y : Levels μ w → Type*}
    [∀ I, AddCommGroup (Y I)] [∀ I, Module k (Y I)] (e : M ≃ₗ[k] ∀ I, Y I)
    (g : ∀ I, Y I ≃ₗ[k] X I) {f : Fin w.length → ∀ I J, X I →ₗ[k] X J}
    (c : Fin w.length → ℕ → kˣ) (hf : ∀ t I J, ¬ I.IsStep t J → f t I J = 0) {d : M → M}
    (hd : ∀ m, levelDiff (fun t I J ↦ (if w[t].2 then c t (J t) else 1) •
      (g J).symm.toLinearMap ∘ₗ f t I J ∘ₗ (g I).toLinearMap) (e m) = e (d m)) :
    ∃ e' : M ≃ₗ[k] ∀ I, X I, (∀ I, ∃ r : kˣ, ∀ m, e' m I = r • g I (e m I)) ∧
      ∀ m, levelDiff f (e' m) = e' (d m) := by
  let f' (t) (I J : Levels μ w) : Y I →ₗ[k] Y J :=
    (if w[t].2 then c t (J t) else 1) • (g J).symm.toLinearMap ∘ₗ f t I J ∘ₗ (g I).toLinearMap
  let a (I) (x : Y I) : X I := levelUnit c I • g I x
  have key (t I J x) : f t I J (a I x) = a J (f' t I J x) := by
    by_cases h : I.IsStep t J
    · simp only [a, f', levelUnit_of_isStep c h]
      generalize (if w[t].2 then c t (J t) else 1) = r
      simp [mul_comm r, mul_smul, Units.smul_def]
    · simp [a, f', hf t I J h]
  refine ⟨e.trans (.piCongrRight fun I ↦ (g I).trans (.smulOfUnit (levelUnit c I))),
    fun I ↦ ⟨levelUnit c I, fun m ↦ rfl⟩, fun m ↦ funext fun J ↦ ?_⟩
  refine .trans ?_ (congrArg (a J) (congrFun (hd m) J))
  change levelDiff f (fun I ↦ a I (e m I)) J = a J (levelDiff f' (e m) J)
  simp [levelDiff, key, a, Finset.smul_sum, smul_comm (levelUnit c J)]

/-- **The complex of a word** is the total complex of modules for all levels, if these are the rings
of the open webs and the maps of the letters correspond up to units. -/
theorem IsWordTerms.exists_equiv {hN : ∑ a, μ a = N} {e : (braidComplex k μ w).carrier ≃ₗ[k]
      ∀ I : Levels μ w, (levelWeb N μ w I).ring k} (he : IsWordTerms hN e)
    (g : ∀ I, (levelWeb N μ w I).ring k ≃ₗ[k] X I) {f : Fin w.length → ∀ I J, X I →ₗ[k] X J}
    (c : Fin w.length → ℕ → kˣ) (hf : ∀ t I J, I.IsStep t J → IsLetterMap t (.id k _) (.id k _)
      ((if w[t].2 then c t (J t) else 1) • (g J).symm.toLinearMap ∘ₗ f t I J ∘ₗ (g I).toLinearMap))
    (hf' : ∀ t I J, ¬ I.IsStep t J → f t I J = 0) :
    ∃ e' : (braidComplex k μ w).carrier ≃ₗ[k] ∀ I, X I,
      (∀ I, ∃ r : kˣ, ∀ m, e' m I = r • g I (e m I)) ∧
        ∀ m, levelDiff f (e' m) = e' ((braidComplex k μ w).d m) :=
  exists_levelEquiv e g c hf' fun m ↦ funext fun J ↦
    he.levelDiff_apply (φ := fun I ↦ .id k _) hf (fun t I J h ↦ by simp [hf' t I J h]) m J

end WebsterWilliamson
