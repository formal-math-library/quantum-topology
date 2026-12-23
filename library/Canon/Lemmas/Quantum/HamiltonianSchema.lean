import Canon.Quantum.HamiltonianSchema
import Canon.Lemmas.Quantum.SiteOperator

/-!
# Lemmas on Hamiltonian schemas

The first part is about the sites of a simplicial complex: membership in `Quantum.sites`,
`Quantum.starSites` and `Quantum.siteDisk`; the closed star of a simplex lies in the disk of
radius `1` about each of its vertices; a vertex or an edge of a graph is determined by its
vertices, so the sites have at most one placement in the graph of the complex, and for it the
disks of the graph are the disks of the complex and the `k`-local Hamiltonians
(`Quantum.IsSiteLocal`) are those of the system on the graph (`Quantum.IsLocalHamiltonian`);
the `k`-local Hamiltonians contain `0` and are closed under sums, so that a sum of terms on
closed stars (`Quantum.sumLocalTerms`) is `1`-local and, for Hermitian terms, Hermitian.

The second part is about isomorphisms of closed stars (`Quantum.IsStarIso`): such a map gives a
bijection between the sites of the two stars.
-/

namespace Quantum

section Sites

variable {n : ℕ} {d : ℕ} {c : Set ℕ} {K : AbstractSimplicialComplex (Fin n)}

/-- The sites are the simplices whose number of vertices lies in `c`. -/
theorem mem_sites {t : Finset (Fin n)} : t ∈ sites c K ↔ t ∈ K.faces ∧ t.card ∈ c := by
  classical
  simp only [sites, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨(K.isRelLowerSet_faces h.1).1, h⟩⟩

/-- A site lies in the closed star of `s` when its union with `s` is a simplex. -/
theorem mem_starSites {s : Finset (Fin n)} {t : sites c K} :
    t ∈ starSites c K s ↔ (t : Finset (Fin n)) ∪ s ∈ K.faces := by
  classical
  simp [starSites]

/-- A site lies in the disk of radius `k` about `v` when all its vertices are at distance at
most `k` from `v`. -/
theorem mem_siteDisk {v : Fin n} {k : ℕ} {t : sites c K} :
    t ∈ siteDisk c K v k ↔ ∀ x ∈ (t : Finset (Fin n)), (skeleton K).edist v x ≤ k := by
  classical
  simp [siteDisk]

/-- A nonempty subset of a simplex is a simplex. -/
theorem subset_mem_faces {s t : Finset (Fin n)} (hs : s ∈ K.faces) (hts : t ⊆ s)
    (ht : t.Nonempty) : t ∈ K.faces :=
  (K.isRelLowerSet_faces hs).2 hts ht

/-- A simplex has a vertex. -/
theorem faces_nonempty {s : Finset (Fin n)} (hs : s ∈ K.faces) : s.Nonempty :=
  (K.isRelLowerSet_faces hs).1

/-- Two vertices of a simplex are equal or adjacent, so at distance at most `1`. -/
theorem edist_le_one_of_mem_faces {s : Finset (Fin n)} (hs : s ∈ K.faces) {v x : Fin n}
    (hv : v ∈ s) (hx : x ∈ s) : (skeleton K).edist v x ≤ 1 := by
  by_cases hvx : v = x
  · subst hvx
    simp
  · have hadj : (skeleton K).Adj v x :=
      ⟨hvx, subset_mem_faces hs (by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hv
        · rw [Finset.mem_singleton.mp ha]; exact hx) (Finset.insert_nonempty _ _)⟩
    exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le

/-- The sites in the closed star of a simplex lie in the disk of radius `1` about each of its
vertices. -/
theorem starSites_subset_siteDisk {s : Finset (Fin n)} {v : Fin n} (hv : v ∈ s) :
    starSites c K s ⊆ siteDisk c K v 1 := by
  intro t ht
  rw [mem_starSites] at ht
  rw [mem_siteDisk]
  intro x hx
  exact_mod_cast edist_le_one_of_mem_faces ht (Finset.mem_union_right _ hv)
    (Finset.mem_union_left _ hx)

/-- The disks about a vertex grow with the radius. -/
theorem siteDisk_mono (v : Fin n) {k k' : ℕ} (h : k ≤ k') :
    siteDisk c K v k ⊆ siteDisk c K v k' := by
  intro t ht
  rw [mem_siteDisk] at ht ⊢
  exact fun x hx => (ht x hx).trans (by exact_mod_cast h)

/-- A vertex or an edge of a graph is determined by its vertices. -/
theorem siteVertices_injective {V : Type*} (Γ : SimpleGraph V) :
    Function.Injective (siteVertices Γ) := by
  have key : ∀ (x : V) (e : Γ.edgeSet), siteVertices Γ (.inl x) ≠ siteVertices Γ (.inr e) := by
    rintro x ⟨e, he⟩ h
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ∈ siteVertices Γ (.inl x) := h ▸ Sym2.mem_mk_left a b
      have hb : b ∈ siteVertices Γ (.inl x) := h ▸ Sym2.mem_mk_right a b
      exact Γ.ne_of_adj ((SimpleGraph.mem_edgeSet Γ).mp he)
        ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
  rintro (x | e) (y | e') h
  · rw [Set.singleton_eq_singleton_iff.mp h]
  · exact absurd h (key x e')
  · exact absurd h.symm (key y e)
  · exact congrArg Sum.inr (Subtype.ext (Sym2.ext fun z => Set.ext_iff.mp h z))

/-- The sites of a complex have at most one placement in its graph at their own vertices. -/
theorem pos_eq_of_siteVertices_eq {pos pos' : sites c K → Fin n ⊕ (skeleton K).edgeSet}
    (hpos : ∀ t : sites c K,
      siteVertices (skeleton K) (pos t) = ((t : Finset (Fin n)) : Set (Fin n)))
    (hpos' : ∀ t : sites c K,
      siteVertices (skeleton K) (pos' t) = ((t : Finset (Fin n)) : Set (Fin n))) :
    pos = pos' :=
  funext fun t => siteVertices_injective _ ((hpos t).trans (hpos' t).symm)

/-- For sites placed in the graph of the complex at their own vertices, the disks of the graph
(`Quantum.disk`) are the disks of the complex (`Quantum.siteDisk`). -/
theorem disk_skeleton_eq_siteDisk (pos : sites c K → Fin n ⊕ (skeleton K).edgeSet)
    (hpos : ∀ t : sites c K,
      siteVertices (skeleton K) (pos t) = ((t : Finset (Fin n)) : Set (Fin n)))
    (v : Fin n) (k : ℕ) : disk (skeleton K) pos v k = siteDisk c K v k := by
  classical
  ext t
  simp [siteDisk, disk, hpos]

/-- A finite sum of operators, each on the qudits in the disk of radius `k` about some vertex
of the complex, is a `k`-local Hamiltonian. -/
theorem isSiteLocal_of_sum_siteDisk {k N : ℕ}
    (h : Fin N → EuclideanSpace ℂ (sites c K → Fin d) →L[ℂ] EuclideanSpace ℂ (sites c K → Fin d))
    (hh : ∀ j, ∃ (v : Fin n) (A : Matrix (siteDisk c K v k → Fin d) (siteDisk c K v k → Fin d) ℂ),
      h j = localOpOn (siteDisk c K v k) A) : IsSiteLocal d c K k (∑ j, h j) :=
  ⟨N, h, hh, rfl⟩

/-- A `k`-local Hamiltonian of a complex is a finite sum of operators, each on the qudits in the
disk of radius `k` about some vertex of the complex. -/
theorem IsSiteLocal.exists_sum_siteDisk {k : ℕ}
    {H : EuclideanSpace ℂ (sites c K → Fin d) →L[ℂ] EuclideanSpace ℂ (sites c K → Fin d)}
    (hH : IsSiteLocal d c K k H) :
    ∃ (N : ℕ) (h : Fin N → EuclideanSpace ℂ (sites c K → Fin d) →L[ℂ]
        EuclideanSpace ℂ (sites c K → Fin d)),
      (∀ j, ∃ (v : Fin n) (A : Matrix (siteDisk c K v k → Fin d) (siteDisk c K v k → Fin d) ℂ),
        h j = localOpOn (siteDisk c K v k) A) ∧ H = ∑ j, h j :=
  hH

/-- For sites placed in the graph of the complex at their own vertices, the `k`-local
Hamiltonians of the complex are the `k`-local Hamiltonians (`Quantum.IsLocalHamiltonian`) of the
many-body system on the graph. -/
theorem isSiteLocal_iff_isLocalHamiltonian_skeleton
    (pos : sites c K → Fin n ⊕ (skeleton K).edgeSet)
    (hpos : ∀ t : sites c K,
      siteVertices (skeleton K) (pos t) = ((t : Finset (Fin n)) : Set (Fin n)))
    (k : ℕ)
    (H : EuclideanSpace ℂ (sites c K → Fin d) →L[ℂ] EuclideanSpace ℂ (sites c K → Fin d)) :
    IsSiteLocal d c K k H ↔ IsLocalHamiltonian (L := fun _ => Fin d) (skeleton K) pos k H := by
  constructor
  · rintro ⟨N, h, hh, rfl⟩
    refine ⟨N, h, fun j => ?_, rfl⟩
    obtain ⟨v, A, hA⟩ := hh j
    refine ⟨v, ?_⟩
    rw [disk_skeleton_eq_siteDisk pos hpos v k]
    exact ⟨A, hA⟩
  · rintro ⟨N, h, hh, rfl⟩
    refine ⟨N, h, fun j => ?_, rfl⟩
    obtain ⟨v, hv⟩ := hh j
    refine ⟨v, ?_⟩
    rw [← disk_skeleton_eq_siteDisk pos hpos v k]
    exact hv

/-- The zero operator is a `k`-local Hamiltonian, the empty sum. -/
theorem isSiteLocal_zero (k : ℕ) : IsSiteLocal d c K k 0 :=
  ⟨0, fun j => j.elim0, fun j => j.elim0, by simp⟩

/-- The sum of two `k`-local Hamiltonians is one. -/
theorem IsSiteLocal.add {k : ℕ}
    {H H' : EuclideanSpace ℂ (sites c K → Fin d) →L[ℂ] EuclideanSpace ℂ (sites c K → Fin d)}
    (hH : IsSiteLocal d c K k H) (hH' : IsSiteLocal d c K k H') :
    IsSiteLocal d c K k (H + H') := by
  obtain ⟨N, h, hh, rfl⟩ := hH
  obtain ⟨N', h', hh', rfl⟩ := hH'
  refine ⟨N + N', Fin.append h h', fun j => ?_, ?_⟩
  · induction j using Fin.addCases with
    | left j => simpa using hh j
    | right j => simpa using hh' j
  · rw [Fin.sum_univ_add]
    simp

/-- A finite sum of `k`-local Hamiltonians is one. -/
theorem isSiteLocal_sum {ι : Type*} (s : Finset ι) {k : ℕ}
    (H : ι → EuclideanSpace ℂ (sites c K → Fin d) →L[ℂ] EuclideanSpace ℂ (sites c K → Fin d))
    (hH : ∀ i ∈ s, IsSiteLocal d c K k (H i)) : IsSiteLocal d c K k (∑ i ∈ s, H i) :=
  Finset.sum_induction H (IsSiteLocal d c K k) (fun _ _ => IsSiteLocal.add) (isSiteLocal_zero k)
    hH

/-- An operator on the sites of a set inside the disk of radius `k` about a vertex is a
`k`-local Hamiltonian. -/
theorem isSiteLocal_localOpOn {k : ℕ} {S : Finset (sites c K)} {v : Fin n}
    (hS : S ⊆ siteDisk c K v k) (A : Matrix (S → Fin d) (S → Fin d) ℂ) :
    IsSiteLocal d c K k (localOpOn S A) := by
  obtain ⟨B, hB⟩ := exists_localOpOn_eq_of_subset (L := fun _ => Fin d) hS A
  have h := isSiteLocal_of_sum_siteDisk (d := d) (k := k) (fun _ : Fin 1 => localOpOn S A)
    fun _ => ⟨v, B, hB⟩
  simpa using h

/-- A `k`-local Hamiltonian is `k'`-local for every `k' ≥ k`. -/
theorem IsSiteLocal.mono {k k' : ℕ} (hk : k ≤ k')
    {H : EuclideanSpace ℂ (sites c K → Fin d) →L[ℂ] EuclideanSpace ℂ (sites c K → Fin d)}
    (hH : IsSiteLocal d c K k H) : IsSiteLocal d c K k' H := by
  obtain ⟨N, h, hh, rfl⟩ := hH
  refine isSiteLocal_sum _ _ fun j _ => ?_
  obtain ⟨v, A, hA⟩ := hh j
  rw [hA]
  exact isSiteLocal_localOpOn (siteDisk_mono v hk) A

/-- A sum of terms on closed stars, with no term at the sets that are not simplices, is a
`1`-local Hamiltonian. -/
theorem isSiteLocal_sumLocalTerms
    (h : ∀ s : Finset (Fin n), Matrix (starSites c K s → Fin d) (starSites c K s → Fin d) ℂ)
    (h0 : ∀ s, s ∉ K.faces → h s = 0) : IsSiteLocal d c K 1 (sumLocalTerms d c K h) := by
  refine isSiteLocal_sum _ _ fun s _ => ?_
  by_cases hs : s ∈ K.faces
  · obtain ⟨v, hv⟩ := faces_nonempty hs
    exact isSiteLocal_localOpOn (starSites_subset_siteDisk hv) (h s)
  · rw [h0 s hs, localOpOn_zero]
    exact isSiteLocal_zero 1

/-- A sum of Hermitian terms on closed stars is Hermitian. -/
theorem isSelfAdjoint_sumLocalTerms
    (h : ∀ s : Finset (Fin n), Matrix (starSites c K s → Fin d) (starSites c K s → Fin d) ℂ)
    (hh : ∀ s, (h s).IsHermitian) : IsSelfAdjoint (sumLocalTerms d c K h) := by
  unfold sumLocalTerms
  exact isSelfAdjoint_sum
    (R := EuclideanSpace ℂ (sites c K → Fin d) →L[ℂ] EuclideanSpace ℂ (sites c K → Fin d)) _
    fun s _ => isSelfAdjoint_localOpOn (L := fun _ => Fin d) (starSites c K s) (h s) (hh s)

/-- The Hamiltonian that a schema gives a complex is Hermitian. -/
theorem HamiltonianSchema.isSelfAdjoint_hamiltonian (S : HamiltonianSchema d c)
    (K : AbstractSimplicialComplex (Fin n)) : IsSelfAdjoint (S.hamiltonian K) :=
  isSelfAdjoint_sumLocalTerms _ (S.isHermitian_localTerm K)

/-- A schema gives the Hamiltonian `0` to a complex that triangulates no closed surface. -/
theorem HamiltonianSchema.hamiltonian_eq_zero (S : HamiltonianSchema d c)
    (hK : ¬IsSurfaceComplex K) : S.hamiltonian K = 0 := by
  rw [HamiltonianSchema.hamiltonian, sumLocalTerms]
  exact Finset.sum_eq_zero fun s _ => by
    rw [S.localTerm_eq_zero_of_not_isSurfaceComplex K s hK, localOpOn_zero]

/-- The Hamiltonian that a schema gives a complex is `1`-local. -/
theorem HamiltonianSchema.isSiteLocal_hamiltonian (S : HamiltonianSchema d c)
    (K : AbstractSimplicialComplex (Fin n)) : IsSiteLocal d c K 1 (S.hamiltonian K) :=
  isSiteLocal_sumLocalTerms _ fun s hs => S.localTerm_eq_zero K s fun h => hs h.2

end Sites

section Domain

variable {d : ℕ} {c : Set ℕ}

/-- The complex of a triangulation of a space with charts in the plane triangulates a closed
surface: the charts are carried to the realisation by the homeomorphism of the triangulation. -/
theorem isSurfaceComplex_complex {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] (T : TriangulationB Y) :
    IsSurfaceComplex T.complex :=
  ⟨{ atlas := Set.range fun x =>
        T.toHomeomorph.toOpenPartialHomeomorph.trans (chartAt _ (T.toHomeomorph x))
     chartAt := fun x =>
        T.toHomeomorph.toOpenPartialHomeomorph.trans (chartAt _ (T.toHomeomorph x))
     mem_chart_source := fun x => by simp
     chart_mem_atlas := fun x => Set.mem_range_self x }⟩

open Classical in
/-- The Hamiltonian schema of a rule `h` of Hermitian terms on closed stars, with no term at the
sets that are not simplices, that obeys the locality law: its terms are those of `h` on the
triangulations of closed surfaces and `0` elsewhere. Uniformity holds with `k = 1`. -/
noncomputable def HamiltonianSchema.ofRule
    (h : ∀ {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)),
      Matrix (starSites c K s → Fin d) (starSites c K s → Fin d) ℂ)
    (hh : ∀ {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)),
      (h K s).IsHermitian)
    (h0 : ∀ {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)),
      s ∉ K.faces → h K s = 0)
    (hloc : ∀ {n m : ℕ} (K : AbstractSimplicialComplex (Fin n))
      (K' : AbstractSimplicialComplex (Fin m)) (s : Finset (Fin n)) (f : Fin n → Fin m),
      IsSurfaceComplex K → IsSurfaceComplex K' → IsStarIso K K' s f →
      ∀ (x y : starSites c K s → Fin d) (x' y' : starSites c K' (s.image f) → Fin d),
        (∀ (t : starSites c K s) (t' : starSites c K' (s.image f)),
          ((t' : sites c K') : Finset (Fin m)) = ((t : sites c K) : Finset (Fin n)).image f →
            x' t' = x t ∧ y' t' = y t) →
        h K' (s.image f) x' y' = h K s x y) :
    HamiltonianSchema d c where
  localTerm K s := if IsSurfaceComplex K then h K s else 0
  isHermitian_localTerm K s := by
    split_ifs
    · exact hh K s
    · exact Matrix.isHermitian_zero
  localTerm_eq_zero K s hs := by
    split_ifs
    · exact h0 K s fun h => hs ⟨(K.isRelLowerSet_faces h).1, h⟩
    · rfl
  localTerm_eq_zero_of_not_isSurfaceComplex _ _ hK := if_neg hK
  localTerm_eq_of_isStarIso K K' s f hK hK' hf x y x' y' hxy := by
    rw [if_pos hK, if_pos hK']
    exact hloc K K' s f hK hK' hf x y x' y' hxy
  exists_isSiteLocal := ⟨1, one_pos, fun K _ => isSiteLocal_sumLocalTerms _ fun s hs => by
    split_ifs
    exact h0 K s hs⟩

variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
  {h : ∀ {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)),
    Matrix (starSites c K s → Fin d) (starSites c K s → Fin d) ℂ}
  {hh} {h0} {hloc}

/-- On a triangulation of a closed surface the schema of a rule has the terms of the rule. -/
theorem HamiltonianSchema.ofRule_localTerm (hK : IsSurfaceComplex K) (s : Finset (Fin n)) :
    (HamiltonianSchema.ofRule h hh h0 hloc).localTerm K s = h K s :=
  if_pos hK

/-- On a triangulation of a closed surface the Hamiltonian of the schema of a rule is the sum
of the terms of the rule. -/
theorem HamiltonianSchema.ofRule_hamiltonian (hK : IsSurfaceComplex K) :
    (HamiltonianSchema.ofRule h hh h0 hloc).hamiltonian K = sumLocalTerms d c K (h K) :=
  congrArg (sumLocalTerms d c K) (funext fun s => HamiltonianSchema.ofRule_localTerm hK s)

end Domain

section StarIso

variable {n m : ℕ} {c : Set ℕ} {K : AbstractSimplicialComplex (Fin n)}
  {K' : AbstractSimplicialComplex (Fin m)} {s : Finset (Fin n)} {f : Fin n → Fin m}

/-- A vertex of a simplex of the closed star of `s` is a vertex of the closed star. -/
theorem insert_mem_faces_of_union_mem {t : Finset (Fin n)} (hts : t ∪ s ∈ K.faces) {v : Fin n}
    (hv : v ∈ t) : insert v s ∈ K.faces :=
  subset_mem_faces hts (Finset.insert_subset (Finset.mem_union_left _ hv)
    Finset.subset_union_right) (Finset.insert_nonempty _ _)

/-- An isomorphism of closed stars is injective on each simplex of the first star. -/
theorem IsStarIso.injOn_of_union_mem (hf : IsStarIso K K' s f) {t : Finset (Fin n)}
    (hts : t ∪ s ∈ K.faces) : Set.InjOn f (t : Set (Fin n)) :=
  hf.1.mono fun _ hv => insert_mem_faces_of_union_mem hts (Finset.mem_coe.mp hv)

/-- An isomorphism of closed stars carries the sites of the first star to sites of the second. -/
theorem IsStarIso.image_mem (hf : IsStarIso K K' s f) {t : Finset (Fin n)}
    (ht : t ∈ sites c K) (hts : t ∪ s ∈ K.faces) :
    t.image f ∈ sites c K' ∧ t.image f ∪ s.image f ∈ K'.faces := by
  rw [mem_sites] at ht
  have h3 : t.image f ∪ s.image f ∈ K'.faces :=
    (hf.2.2 t fun v hv => insert_mem_faces_of_union_mem hts hv).mp hts
  refine ⟨mem_sites.mpr ⟨subset_mem_faces h3 Finset.subset_union_left
    ((faces_nonempty ht.1).image f), ?_⟩, h3⟩
  rw [Finset.card_image_of_injOn (hf.injOn_of_union_mem hts)]
  exact ht.2

/-- An isomorphism of closed stars reaches every site of the second star. -/
theorem IsStarIso.exists_image_eq (hf : IsStarIso K K' s f) {t' : Finset (Fin m)}
    (ht' : t' ∈ sites c K') (hts : t' ∪ s.image f ∈ K'.faces) :
    ∃ t, t ∈ sites c K ∧ t ∪ s ∈ K.faces ∧ t.image f = t' := by
  classical
  rw [mem_sites] at ht'
  set t : Finset (Fin n) := Finset.univ.filter fun v => insert v s ∈ K.faces ∧ f v ∈ t' with ht
  have himg : t.image f = t' := by
    ext w
    simp only [Finset.mem_image, ht, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩
      exact hv
    · intro hw
      obtain ⟨v, hv, rfl⟩ := hf.2.1 w (subset_mem_faces hts
        (Finset.insert_subset (Finset.mem_union_left _ hw) Finset.subset_union_right)
        (Finset.insert_nonempty _ _))
      exact ⟨v, ⟨hv, hw⟩, rfl⟩
  have hstar : ∀ v ∈ t, insert v s ∈ K.faces := fun v hv => by
    rw [ht, Finset.mem_filter] at hv
    exact hv.2.1
  have hts' : t ∪ s ∈ K.faces := (hf.2.2 t hstar).mpr (by rw [himg]; exact hts)
  have hne : t.Nonempty := by
    rw [← Finset.image_nonempty (f := f), himg]
    exact faces_nonempty ht'.1
  refine ⟨t, mem_sites.mpr ⟨subset_mem_faces hts' Finset.subset_union_left hne, ?_⟩, hts',
    himg⟩
  rw [← Finset.card_image_of_injOn (hf.injOn_of_union_mem hts'), himg]
  exact ht'.2

/-- Every site of the closed star of `s` has an image among the sites of the second star. -/
theorem IsStarIso.exists_starSite (hf : IsStarIso K K' s f) (t : starSites c K s) :
    ∃ t' : starSites c K' (s.image f),
      ((t' : sites c K') : Finset (Fin m)) = ((t : sites c K) : Finset (Fin n)).image f := by
  obtain ⟨h1, h2⟩ := hf.image_mem (c := c) t.1.2 (mem_starSites.mp t.2)
  exact ⟨⟨⟨_, h1⟩, mem_starSites.mpr h2⟩, rfl⟩

/-- Every site of the second star is the image of a site of the closed star of `s`. -/
theorem IsStarIso.exists_starSite_symm (hf : IsStarIso K K' s f)
    (t' : starSites c K' (s.image f)) :
    ∃ t : starSites c K s,
      ((t' : sites c K') : Finset (Fin m)) = ((t : sites c K) : Finset (Fin n)).image f := by
  obtain ⟨t, h1, h2, h3⟩ := hf.exists_image_eq (c := c) t'.1.2 (mem_starSites.mp t'.2)
  exact ⟨⟨⟨t, h1⟩, mem_starSites.mpr h2⟩, h3.symm⟩

/-- Two sites of the closed star of `s` with the same image are equal. -/
theorem IsStarIso.starSite_injective (hf : IsStarIso K K' s f) {t₁ t₂ : starSites c K s}
    (h : ((t₁ : sites c K) : Finset (Fin n)).image f =
      ((t₂ : sites c K) : Finset (Fin n)).image f) : t₁ = t₂ := by
  have h1 := mem_starSites.mp t₁.2
  have h2 := mem_starSites.mp t₂.2
  have hinj : Set.InjOn f ((((t₁ : sites c K) : Finset (Fin n)) ∪
      ((t₂ : sites c K) : Finset (Fin n)) : Finset (Fin n)) : Set (Fin n)) :=
    hf.1.mono fun v hv => by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hv | hv
      · exact insert_mem_faces_of_union_mem h1 hv
      · exact insert_mem_faces_of_union_mem h2 hv
  apply Subtype.ext
  apply Subtype.ext
  have key : ∀ a b : Finset (Fin n), a ⊆ (t₁ : sites c K) ∪ (t₂ : sites c K) →
      b ⊆ (t₁ : sites c K) ∪ (t₂ : sites c K) → a.image f = b.image f → a ⊆ b := by
    intro a b ha hb hab v hv
    have hfv : f v ∈ b.image f := hab ▸ Finset.mem_image_of_mem f hv
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hfv
    rwa [← hinj (Finset.mem_coe.mpr (hb hu)) (Finset.mem_coe.mpr (ha hv)) huv]
  exact Finset.Subset.antisymm
    (key _ _ Finset.subset_union_left Finset.subset_union_right h)
    (key _ _ Finset.subset_union_right Finset.subset_union_left h.symm)

/-- An isomorphism of closed stars carries `s` to a simplex exactly when `s` is a simplex. -/
theorem IsStarIso.image_mem_faces_iff (hf : IsStarIso K K' s f) :
    s.image f ∈ K'.faces ↔ s ∈ K.faces := by
  simpa using (hf.2.2 ∅ (by simp)).symm

/-- Configurations that correspond under an isomorphism of closed stars are equal together. -/
theorem IsStarIso.config_eq_iff {d : ℕ} (hf : IsStarIso K K' s f)
    {x y : starSites c K s → Fin d} {x' y' : starSites c K' (s.image f) → Fin d}
    (h : ∀ (t : starSites c K s) (t' : starSites c K' (s.image f)),
      ((t' : sites c K') : Finset (Fin m)) = ((t : sites c K) : Finset (Fin n)).image f →
        x' t' = x t ∧ y' t' = y t) : x' = y' ↔ x = y := by
  constructor
  · intro hxy
    funext t
    obtain ⟨t', ht'⟩ := hf.exists_starSite t
    rw [← (h t t' ht').1, ← (h t t' ht').2, hxy]
  · intro hxy
    funext t'
    obtain ⟨t, ht⟩ := hf.exists_starSite_symm t'
    rw [(h t t' ht).1, (h t t' ht).2, hxy]

end StarIso

end Quantum
