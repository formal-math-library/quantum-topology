import Canon.KnotContact.StableTameIsomorphism
import Canon.Lemmas.NgDGA.StableEquiv

/-!
# Stable equivalence, stable tame isomorphism and homology

A tame map is a composite of elementary automorphisms after a permutation of generators, so stably
equivalent algebras are stable tame isomorphic. Their homology algebras are isomorphic by a map
that keeps degrees: a stabilisation has a contracting homotopy, and a chain equivalence is
invertible.
-/

noncomputable section

namespace NgDGA

open KnotContact

variable {R : Type*} [CommRing R] {X Y W : Type*}
  {deg : X → ℕ} {d : X → FreeAlgebra R X} {deg' : Y → ℕ} {d' : Y → FreeAlgebra R Y}
  {deg'' : W → ℕ} {d'' : W → FreeAlgebra R W}

/-- A chain map that changes one generator by a unit and a term in the others and fixes the others
is an elementary automorphism. -/
theorem isElementaryAutomorphism_of_apply {M : Type*} [AddCommMonoid M] {deg : X → M}
    {D D' : FreeAlgebra R X →ₗ[R] FreeAlgebra R X} {E : FreeAlgebra R X →ₐ[R] FreeAlgebra R X}
    (hE : ∃ (x : X) (u : Rˣ) (v : FreeAlgebra R X), v ∈ homog R deg (deg x) ∧
      v ∈ Algebra.adjoin R (FreeAlgebra.ι R '' {x}ᶜ) ∧
      E (FreeAlgebra.ι R x) = (u : R) • FreeAlgebra.ι R x + v ∧
      ∀ y, y ≠ x → E (FreeAlgebra.ι R y) = FreeAlgebra.ι R y)
    (h : ∀ p, E (D p) = D' (E p)) : IsElementaryAutomorphism deg D D' E :=
  ⟨hE, h⟩

/-- A composite of elementary maps in natural degrees that is a chain map is a composite of
elementary automorphisms that are chain maps, for the degrees read as integers: the differential
is transported along the factors. -/
theorem isElementaryComposite_prod (l : List (FreeAlgebra R X →ₐ[R] FreeAlgebra R X))
    (hl : ∀ E ∈ l, IsElem deg E) {D D' : FreeAlgebra R X →ₗ[R] FreeAlgebra R X}
    (h : ∀ p, l.prod (D p) = D' (l.prod p)) :
    IsElementaryComposite (fun x => (deg x : ℤ)) D D' l.prod := by
  induction l generalizing D' with
  | nil =>
    obtain rfl : D = D' := LinearMap.ext fun p => by simpa using h p
    exact .refl
  | cons E l ih =>
    obtain ⟨G, -, hEG, hGE⟩ := exists_tame_inverse (hl E List.mem_cons_self).mem_tame
    obtain ⟨x, u, v, hv, hE⟩ := hl E List.mem_cons_self
    rw [List.prod_cons]
    refine Relation.ReflTransGen.tail (b := (G.toLinearMap ∘ₗ D' ∘ₗ E.toLinearMap, l.prod))
      (ih (fun E' hE' => hl E' (List.mem_cons_of_mem _ hE')) fun p => ?_)
      ⟨E, isElementaryAutomorphism_of_apply
        ⟨x, u, v, by rw [homog_intCast]; exact hv, hE⟩ fun p => ?_, rfl⟩
    · change l.prod (D p) = G (D' (E (l.prod p)))
      have h' := h p
      rw [List.prod_cons, AlgHom.mul_apply, AlgHom.mul_apply] at h'
      rw [← h', ← AlgHom.mul_apply G E, hGE, AlgHom.one_apply]
    · change E (G (D' (E p))) = D' (E p)
      rw [← AlgHom.mul_apply, hEG, AlgHom.one_apply]

/-- A stabilisation in natural degrees, read as integers. -/
theorem stabilisationDegree_intCast {m : ℕ} (k : Fin m → ℕ) :
    stabilisationDegree deg (fun i => (k i : ℤ)) = fun z => (stabDeg deg k z : ℤ) := by
  funext z
  rcases z with z | i | i <;> simp [stabilisationDegree, stabDeg]

/-- The differential of a stabilisation in natural degrees. -/
theorem stabilisation_intCast (d : X → FreeAlgebra R X) {m : ℕ} (k : Fin m → ℕ) :
    stabilisation deg d (fun i => (k i : ℤ)) = signedDer (stabDeg deg k) (stabGen d) := by
  rw [stabilisation, stabilisationDegree_intCast]
  congr 1
  funext x
  rcases x with x | i | i <;> rfl

/-- A tame map is a product of elementary maps after a permutation of generators. -/
theorem exists_elementary_prod {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} (h : F ∈ tame R deg) :
    ∃ l : List (FreeAlgebra R X →ₐ[R] FreeAlgebra R X),
      (∀ E ∈ l, IsElem deg E) ∧
        ∃ π : Equiv.Perm X, (∀ x, deg (π x) = deg x) ∧ F = l.prod * rename R π := by
  induction h using Submonoid.closure_induction_left with
  | one =>
    exact ⟨[], by simp, Equiv.refl X, fun _ => rfl, by ext; simp⟩
  | mul_left G hG F _ ih =>
    obtain ⟨l, hl, π, hπ, rfl⟩ := ih
    rcases hG with hG | ⟨ρ, hρ, hx⟩
    · exact ⟨G :: l, by simpa using ⟨hG, hl⟩, π, hπ, by rw [List.prod_cons, mul_assoc]⟩
    · let T : (FreeAlgebra R X →ₐ[R] FreeAlgebra R X) → (FreeAlgebra R X →ₐ[R] FreeAlgebra R X) :=
        fun E => ((rename R ρ).comp E).comp (rename R ρ.symm)
      have hG' : G = rename R ρ := by ext x; simp [hx]
      have hT : ∀ l : List (FreeAlgebra R X →ₐ[R] FreeAlgebra R X),
          rename R ρ * l.prod = (l.map T).prod * rename R ρ := by
        intro l
        induction l with
        | nil => simp
        | cons E l ih =>
          have hc : T E * rename R ρ = rename R ρ * E := by ext x; simp [T]
          rw [List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, ← ih, ← mul_assoc,
            ← mul_assoc, hc]
      refine ⟨l.map T, ?_, π.trans ρ, fun x => by simp [hρ, hπ], ?_⟩
      · intro E hE
        obtain ⟨E₀, hE₀, rfl⟩ := List.mem_map.1 hE
        obtain ⟨g, u, v, hv, hv', hk, hfix⟩ := hl E₀ hE₀
        refine ⟨ρ g, u, rename R ρ v, ?_, ?_, ?_, ?_⟩
        · rw [hρ]; exact rename_mem_homog hρ hv
        · exact rename_mem_adjoin (fun x hx => by simpa using hx) hv'
        · simp [T, hk]
        · intro y hy
          have : ρ.symm y ≠ g := fun e => hy (by simp [← e])
          simp [T, hfix _ this]
      · rw [hG', ← mul_assoc, hT, mul_assoc]
        congr 1
        ext x
        simp

/-- Stably equivalent algebras are stable tame isomorphic. -/
theorem StableEquiv.isStableTameIsomorphic (h : StableEquiv deg d deg' d') :
    IsStableTameIsomorphic deg d deg' d' := by
  obtain ⟨m, m', k, k', hc⟩ := h
  obtain ⟨e, he, F, hF, hd⟩ := hc.symm
  obtain ⟨l, hl, π, hπ, rfl⟩ := exists_elementary_prod hF
  refine ⟨m, m', fun i => (k i : ℤ), fun i => (k' i : ℤ),
    (l.prod * rename R π).comp (rename R e.symm), ?_⟩
  rw [stabilisationDegree_intCast, stabilisationDegree_intCast, stabilisation_intCast,
    stabilisation_intCast]
  let σ := e.symm.trans π
  have hσ : ∀ p, rename R σ p = rename R π (rename R e.symm p) := fun p => by
    rw [rename_rename]; rfl
  refine ⟨σ, (rename R σ).toLinearMap ∘ₗ signedDer (stabDeg deg k) (stabGen d) ∘ₗ
      (rename R σ.symm).toLinearMap, l.prod, fun x => ?_, fun p => ?_,
    isElementaryComposite_prod l hl fun p => ?_, AlgHom.ext fun p => ?_⟩
  · change (stabDeg deg' k' (π (e.symm x)) : ℤ) = stabDeg deg k x
    rw [hπ, ← he, e.apply_symm_apply]
  · change rename R σ (signedDer _ _ p) = rename R σ (signedDer _ _ (rename R σ.symm (rename R σ p)))
    simp
  · change l.prod (rename R σ (signedDer _ _ (rename R σ.symm p))) = _
    have h := (chainEquiv_apply he hF hd (rename R σ.symm p)).symm
    simp only [AlgHom.mul_apply, ← hσ] at h
    rw [h]
    simp
  · change l.prod (rename R π (rename R e.symm p)) = l.prod (rename R σ p)
    rw [hσ]

/-- The homology algebras are isomorphic by a map that keeps degrees. -/
def HomologyEquiv (deg : X → ℕ) (d : X → FreeAlgebra R X) (deg' : Y → ℕ)
    (d' : Y → FreeAlgebra R Y) : Prop :=
  ∃ φ : Homology deg d ≃ₐ[R] Homology deg' d',
    ∀ k, (homologyDegree deg d k).map φ.toLinearMap = homologyDegree deg' d' k

/-- Homology isomorphism is symmetric. -/
theorem HomologyEquiv.symm (h : HomologyEquiv deg d deg' d') : HomologyEquiv deg' d' deg d := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, fun k => ?_⟩
  rw [← hφ k, ← Submodule.map_comp]
  convert Submodule.map_id _
  ext x
  exact φ.symm_apply_apply x

/-- Homology isomorphism is transitive. -/
theorem HomologyEquiv.trans (h : HomologyEquiv deg d deg' d')
    (h' : HomologyEquiv deg' d' deg'' d'') : HomologyEquiv deg d deg'' d'' := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  refine ⟨φ.trans ψ, fun k => ?_⟩
  rw [← hψ, ← hφ, ← Submodule.map_comp]
  rfl

/-- The map of cycles of a chain map. -/
def cyclesMap (F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y)
    (h : ∀ p, signedDer deg' d' (F p) = F (signedDer deg d p)) :
    cycles deg d →ₐ[R] cycles deg' d' :=
  (F.comp (cycles deg d).val).codRestrict _ fun a => by
    change signedDer deg' d' (F a) = 0
    rw [h, a.2, map_zero]

/-- The map of homology of a chain map. -/
def homologyMap (F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y)
    (h : ∀ p, signedDer deg' d' (F p) = F (signedDer deg d p)) :
    Homology deg d →ₐ[R] Homology deg' d' :=
  RingQuot.liftAlgHom R ⟨(Homology.mk deg' d').comp (cyclesMap F h), fun a b hab => by
    obtain ⟨q, hq⟩ := hab
    refine RingQuot.mkAlgHom_rel R (s := Homologous deg' d') ⟨F q, ?_⟩
    rw [h, hq, map_sub]
    rfl⟩

/-- The map of homology on a class. -/
theorem homologyMap_mk (F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y)
    (h : ∀ p, signedDer deg' d' (F p) = F (signedDer deg d p)) (a : cycles deg d) :
    homologyMap F h (Homology.mk deg d a) = Homology.mk deg' d' (cyclesMap F h a) :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- Chain maps that respect degrees and are inverse up to boundaries give an isomorphism of
homology. -/
theorem HomologyEquiv.of_inverse (F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y)
    (G : FreeAlgebra R Y →ₐ[R] FreeAlgebra R X)
    (hF : ∀ p, signedDer deg' d' (F p) = F (signedDer deg d p))
    (hG : ∀ p, signedDer deg d (G p) = G (signedDer deg' d' p))
    (hFd : ∀ x, F (FreeAlgebra.ι R x) ∈ homog R deg' (deg x))
    (hGd : ∀ y, G (FreeAlgebra.ι R y) ∈ homog R deg (deg' y))
    (hGF : ∀ a, signedDer deg d a = 0 → G (F a) - a ∈ LinearMap.range (signedDer deg d))
    (hFG : ∀ a, signedDer deg' d' a = 0 → F (G a) - a ∈ LinearMap.range (signedDer deg' d')) :
    HomologyEquiv deg d deg' d' := by
  have h1 : (homologyMap F hF).comp (homologyMap G hG) = AlgHom.id R _ := by
    refine RingQuot.ringQuot_ext' R _ _ (AlgHom.ext fun a => ?_)
    change homologyMap F hF (homologyMap G hG (Homology.mk deg' d' a)) = Homology.mk deg' d' a
    rw [homologyMap_mk, homologyMap_mk]
    exact RingQuot.mkAlgHom_rel R (s := Homologous deg' d') (hFG a a.2)
  have h2 : (homologyMap G hG).comp (homologyMap F hF) = AlgHom.id R _ := by
    refine RingQuot.ringQuot_ext' R _ _ (AlgHom.ext fun a => ?_)
    change homologyMap G hG (homologyMap F hF (Homology.mk deg d a)) = Homology.mk deg d a
    rw [homologyMap_mk, homologyMap_mk]
    exact RingQuot.mkAlgHom_rel R (s := Homologous deg d) (hGF a a.2)
  refine ⟨AlgEquiv.ofAlgHom (homologyMap F hF) (homologyMap G hG) h1 h2,
    fun k => le_antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨cyclesMap F hF a, map_mem_homog hFd ha, (homologyMap_mk F hF a).symm⟩
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨homologyMap G hG (Homology.mk deg' d' a),
      ⟨cyclesMap G hG a, map_mem_homog hGd ha, (homologyMap_mk G hG a).symm⟩, ?_⟩
    exact DFunLike.congr_fun h1 (Homology.mk deg' d' a)

/-- A stabilisation keeps the homology. -/
theorem homologyEquiv_stab {P : Type*} (k : P → ℕ)
    (hd : ∀ x, d x ∈ homog R deg (deg x - 1)) (hd0 : ∀ x, deg x = 0 → d x = 0) :
    HomologyEquiv deg d (stabDeg deg k) (stabGen d) := by
  have hI : ∀ x, stabIncl R X P (FreeAlgebra.ι R x) ∈ homog R (stabDeg deg k) (deg x) :=
    fun x => stabIncl_mem_homog (ι_mem_homog deg x)
  have hP : ∀ x, stabProj R X P (FreeAlgebra.ι R x) ∈ homog R deg (stabDeg deg k x) := by
    rintro (x | i | i)
    · simpa [stabProj, stabDeg] using ι_mem_homog (R := R) deg x
    · simp [stabProj]
    · simp [stabProj]
  refine HomologyEquiv.of_inverse (stabIncl R X P) (stabProj R X P)
    (intertwine hI fun x => by simp [stabIncl, stabGen]) (intertwine hP ?_) hI hP
    (fun a _ => by simp) fun a ha => ?_
  · rintro (x | i | i)
    · simp [stabProj, stabGen]
      simpa [stabProj] using (stabProj_stabIncl (P := P) (d x)).symm
    all_goals simp [stabProj, stabGen]
  · refine ⟨-stabHom R deg k a, ?_⟩
    have h := stabHom_spec (P := P) (k := k) hd hd0 a
    rw [ha, map_zero, add_zero] at h
    rw [map_neg, h, neg_sub]

/-- Chain equivalent algebras have isomorphic homology. -/
theorem ChainEquiv.homologyEquiv (h : ChainEquiv deg d deg' d') :
    HomologyEquiv deg d deg' d' := by
  obtain ⟨e, he, F, hF, hd⟩ := h
  obtain ⟨G, hG, hFG, hGF⟩ := exists_tame_inverse hF
  have hes : ∀ y, deg (e.symm y) = deg' y := fun y => by rw [← he, e.apply_symm_apply]
  have hΦ : ∀ p, signedDer deg d ((F.comp (rename R e.symm)) p) =
      (F.comp (rename R e.symm)) (signedDer deg' d' p) := fun p => chainEquiv_apply he hF hd p
  have inv₁ : ∀ p, (rename R e) (G (F (rename R e.symm p))) = p := fun p => by
    rw [← AlgHom.mul_apply, hGF, AlgHom.one_apply]; simp
  have inv₂ : ∀ p, F (rename R e.symm (rename R e (G p))) = p := fun p => by
    rw [rename_symm_rename, ← AlgHom.mul_apply, hFG, AlgHom.one_apply]
  have hΨ : ∀ p, signedDer deg' d' (((rename R e).comp G) p) =
      ((rename R e).comp G) (signedDer deg d p) := fun p => by
    have h := hΦ (rename R e (G p))
    simp only [AlgHom.comp_apply, inv₂] at h ⊢
    rw [h, inv₁]
  refine HomologyEquiv.of_inverse ((rename R e).comp G) (F.comp (rename R e.symm)) hΨ hΦ
    (fun x => rename_mem_homog he (tame_mem_homog hG x))
    (fun y => map_mem_homog (tame_mem_homog hF) (rename_mem_homog hes (ι_mem_homog deg' y)))
    (fun a _ => ?_) fun a _ => ?_
  · simp only [AlgHom.comp_apply, inv₂, sub_self, zero_mem]
  · simp only [AlgHom.comp_apply, inv₁, sub_self, zero_mem]

/-- Stably equivalent algebras whose differentials lower the degree have isomorphic homology. -/
theorem StableEquiv.homologyEquiv (h : StableEquiv deg d deg' d')
    (hd : ∀ x, d x ∈ homog R deg (deg x - 1)) (hd0 : ∀ x, deg x = 0 → d x = 0)
    (hd' : ∀ y, d' y ∈ homog R deg' (deg' y - 1)) (hd0' : ∀ y, deg' y = 0 → d' y = 0) :
    HomologyEquiv deg d deg' d' := by
  obtain ⟨m, m', k, k', hc⟩ := h
  exact ((homologyEquiv_stab k hd hd0).trans hc.homologyEquiv).trans
    (homologyEquiv_stab k' hd' hd0').symm

end NgDGA
