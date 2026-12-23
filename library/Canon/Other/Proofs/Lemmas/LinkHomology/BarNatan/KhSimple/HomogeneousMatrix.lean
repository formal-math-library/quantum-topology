import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BlockMatrix
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleBlocks
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Isomorphisms
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SignedBlocks
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DottedDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleBracket

/-!
# Homogeneous matrices of the invariance proofs

The matrices of which the homotopy equivalences of the Reidemeister moves are made have a
cobordism degree: splittings of the states and matched blocks zero, edges minus one, births and
deaths one. So do the cones built from them, and a retraction by homogeneous matrices gives a
homogeneous homotopy equivalence of brackets.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UndottedCob

variable {n : ℕ} {k : Type*} [CommRing k]

/-- The cobordism that gives birth to a circle has degree one. -/
theorem degree_cupOn (S : Smoothing n) : (Cobordism.cupOn S Unit).degree = 1 := by
  rw [(Cobordism.isUndotted_cupOn S Unit).degree_eq]
  simp [Cobordism.capOff, Cobordism.flip, Cobordism.sideBySide, Cobordism.caps, Cobordism.id,
    Cobordism.idComponents, Cobordism.cylinder, Cobordism.curtain, Multiset.map_map,
    Function.comp_def, ComponentData.map_degree]

/-- The cobordism that caps a circle has degree one. -/
theorem degree_capOff (S : Smoothing n) : (Cobordism.capOff S Unit).degree = 1 := by
  rw [(Cobordism.isUndotted_capOff S Unit).degree_eq]
  simp [Cobordism.capOff, Cobordism.sideBySide, Cobordism.caps, Cobordism.id,
    Cobordism.idComponents, Cobordism.cylinder, Cobordism.curtain, Multiset.map_map,
    Function.comp_def, ComponentData.map_degree]

/-- Capping a circle has degree one. -/
theorem cap_mem_homDegree (S : Smoothing n) : cap k S ∈ homDegree k 1 _ _ :=
  Submodule.subset_span ⟨_, Cobordism.isUndotted_capOff S Unit, degree_capOff S, rfl⟩

/-- Giving birth to a circle has degree one. -/
theorem cup_mem_homDegree (S : Smoothing n) : cup k S ∈ homDegree k 1 _ _ :=
  Submodule.subset_span ⟨_, Cobordism.isUndotted_cupOn S Unit, degree_cupOn S, rfl⟩

/-- Merging a circle has degree minus one: a born circle that is merged is the identity. -/
theorem merge_mem_homDegree (S : Smoothing n) (x : S.Circle ⊕ Fin n) :
    merge k S x ∈ homDegree k (-1) _ _ := by
  refine Submodule.subset_span ⟨Cobordism.mergeAt S x, Cobordism.isUndotted_mergeAt S x, ?_, rfl⟩
  have h := (Cobordism.cupOn S Unit).degree_comp (Cobordism.mergeAt S x)
  rw [Cobordism.cupOn_comp_mergeAt, degree_cupOn, Cobordism.degree_id] at h
  omega

/-- Splitting a circle off has degree minus one: a circle split off and capped is the
identity. -/
theorem split_mem_homDegree (S : Smoothing n) (x : S.Circle ⊕ Fin n) :
    split k S x ∈ homDegree k (-1) _ _ := by
  refine Submodule.subset_span ⟨Cobordism.splitAt S x, Cobordism.isUndotted_splitAt S x, ?_, rfl⟩
  have h := (Cobordism.splitAt S x).degree_comp (Cobordism.capOff S Unit)
  rw [Cobordism.splitAt_comp_capOff, degree_capOff, Cobordism.degree_id] at h
  omega

/-- All entries of a matrix have cobordism degree `d`. -/
abbrev IsHomogeneousMatrix (d : ℤ) {M N : Mat_ (UndottedCob k n)} (F : M ⟶ N) : Prop :=
  ∀ i j, F i j ∈ homDegree k d (M.X i) (N.X j)

/-- Degrees of matrices add up. -/
theorem IsHomogeneousMatrix.comp {d e : ℤ} {M N K : Mat_ (UndottedCob k n)} {F : M ⟶ N}
    {G : N ⟶ K} (hF : IsHomogeneousMatrix d F) (hG : IsHomogeneousMatrix e G) :
    IsHomogeneousMatrix (d + e) (F ≫ G) := fun i j => by
  rw [Mat_.comp_apply]
  exact Submodule.sum_mem _ fun a _ => comp_mem_homDegree (hF i a) (hG a j)

/-- Degrees of matrices add up, the sum given. -/
theorem IsHomogeneousMatrix.comp_eq {d e c : ℤ} {M N K : Mat_ (UndottedCob k n)} {F : M ⟶ N}
    {G : N ⟶ K} (hF : IsHomogeneousMatrix d F) (hG : IsHomogeneousMatrix e G)
    (h : d + e = c := by norm_num) : IsHomogeneousMatrix c (F ≫ G) :=
  h ▸ hF.comp hG

/-- Differences of homogeneous matrices are homogeneous. -/
theorem IsHomogeneousMatrix.sub {d : ℤ} {M N : Mat_ (UndottedCob k n)} {F G : M ⟶ N}
    (hF : IsHomogeneousMatrix d F) (hG : IsHomogeneousMatrix d G) :
    IsHomogeneousMatrix d (F - G) := fun i j => Submodule.sub_mem _ (hF i j) (hG i j)

/-- Projecting to a block of summands and including it have degree zero if the isomorphisms of
the summands do. -/
theorem isHomogeneousMatrix_splitting (M : Mat_ (UndottedCob k n)) {κ : Type} [DecidableEq κ]
    {I : κ → Type} [∀ a, Fintype (I a)] (ρ : (Σ a, I a) ≃ M.ι) (G : ∀ a, I a → UndottedCob k n)
    (φ : ∀ x, M.X (ρ x) ≅ G x.1 x.2)
    (hφ : ∀ x, (φ x).hom ∈ homDegree k 0 _ _ ∧ (φ x).inv ∈ homDegree k 0 _ _) (a : κ) :
    IsHomogeneousMatrix 0 ((Mat_.splitting M ρ G φ).π a) ∧
      IsHomogeneousMatrix 0 ((Mat_.splitting M ρ G φ).ι a) := by
  have key : ∀ {p : Prop} {inst : Decidable p} {X Y : UndottedCob k n} (f : p → (X ⟶ Y)),
      (∀ hp, f hp ∈ homDegree k 0 X Y) → @dite _ p inst f (fun _ => 0) ∈ homDegree k 0 X Y := by
    intro p inst X Y f hf
    cases inst with
    | isTrue hp => exact hf hp
    | isFalse hp => exact Submodule.zero_mem _
  exact ⟨fun S B => key _ fun _ =>
      zero_add (0 : ℤ) ▸ comp_mem_homDegree (eqToHom_mem_homDegree _) (hφ ⟨a, B⟩).1,
    fun B S => key _ fun _ =>
      zero_add (0 : ℤ) ▸ comp_mem_homDegree (hφ ⟨a, B⟩).2 (eqToHom_mem_homDegree _)⟩

/-- Sums of homogeneous matrices are homogeneous. -/
theorem IsHomogeneousMatrix.add {d : ℤ} {M N : Mat_ (UndottedCob k n)} {F G : M ⟶ N}
    (hF : IsHomogeneousMatrix d F) (hG : IsHomogeneousMatrix d G) :
    IsHomogeneousMatrix d (F + G) := fun i j => Submodule.add_mem _ (hF i j) (hG i j)

/-- Finite sums of homogeneous matrices are homogeneous. -/
theorem IsHomogeneousMatrix.sum {ι : Type*} {d : ℤ} {M N : Mat_ (UndottedCob k n)} (s : Finset ι)
    {F : ι → (M ⟶ N)} (hF : ∀ a ∈ s, IsHomogeneousMatrix d (F a)) :
    IsHomogeneousMatrix d (∑ a ∈ s, F a) :=
  Finset.sum_induction F (IsHomogeneousMatrix d) (fun _ _ => IsHomogeneousMatrix.add)
    (fun _ _ => Submodule.zero_mem _) hF

/-- The identity matrix has degree zero. -/
theorem isHomogeneousMatrix_id (M : Mat_ (UndottedCob k n)) : IsHomogeneousMatrix 0 (𝟙 M) :=
  fun i j => by
  by_cases hij : i = j
  · subst hij
    rw [Mat_.id_apply_self]
    exact id_mem_homDegree _
  · rw [Mat_.id_apply_of_ne _ _ _ hij]
    exact Submodule.zero_mem _

/-- The matrices of the direct sum of direct sums have degree zero. -/
theorem isHomogeneousMatrix_sigmaBicone {κ : Type} [Fintype κ] [DecidableEq κ]
    (F : κ → Mat_ (UndottedCob k n)) (a : κ) :
    IsHomogeneousMatrix 0 ((Mat_.sigmaBicone F).π a) ∧
      IsHomogeneousMatrix 0 ((Mat_.sigmaBicone F).ι a) :=
  isHomogeneousMatrix_splitting (M := ⟨Σ a, (F a).ι, fun x => (F x.1).X x.2⟩) (Equiv.refl _)
    (fun a => (F a).X) (fun _ => Iso.refl _)
    (fun _ => ⟨id_mem_homDegree _, id_mem_homDegree _⟩) a

/-- An entry of a homogeneous endomorphism of a sum of blocks is homogeneous. -/
theorem IsHomogeneousMatrix.entry {κ : Type} {F : κ → Mat_ (UndottedCob k n)}
    {b : Limits.Bicone F} {D : b.pt ⟶ b.pt} {d : ℤ} (hD : IsHomogeneousMatrix d D)
    (hπ : ∀ a, IsHomogeneousMatrix 0 (b.π a)) (hι : ∀ a, IsHomogeneousMatrix 0 (b.ι a))
    (i j : κ) : IsHomogeneousMatrix d (b.entry D i j) := by
  exact (hι i).comp_eq (hD.comp_eq (c := d) (hπ j) (add_zero d)) (zero_add d)

section Cone

variable {F G : Bool → Mat_ (UndottedCob k n)} {b : Limits.Bicone F} {b' : Limits.Bicone G}
  {D : b.pt ⟶ b.pt} {D' : b'.pt ⟶ b'.pt} {ht : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt}
  {hlow : b.entry D true false = 0} {ht' : ∑ i, b'.π i ≫ b'.ι i = 𝟙 b'.pt}
  {hlow' : b'.entry D' true false = 0} {hd : D ≫ D = 0}
  (hπ : ∀ a, IsHomogeneousMatrix 0 (b.π a)) (hι : ∀ a, IsHomogeneousMatrix 0 (b.ι a))
  (hπ' : ∀ a, IsHomogeneousMatrix 0 (b'.π a)) (hι' : ∀ a, IsHomogeneousMatrix 0 (b'.ι a))
  (hD : IsHomogeneousMatrix (-1) D)

include hπ hι hπ' hι' hD

/-- Retracting the source of a cone in degree zero retracts the cone in degree zero. -/
theorem isHomogeneousMatrix_coneSource {e : F true ≅ G true}
    {he : b.entry D true true ≫ e.hom = e.hom ≫ b'.entry D' true true}
    {r : DeformationRetraction (b.entry D false false) (b'.entry D' false false)}
    {hψ : r.g ≫ b.entry D false true ≫ e.hom = b'.entry D' false true}
    (hf : IsHomogeneousMatrix 0 r.f) (hg : IsHomogeneousMatrix 0 r.g)
    (hh : IsHomogeneousMatrix 1 r.h) (h₁ : IsHomogeneousMatrix 0 e.hom)
    (h₂ : IsHomogeneousMatrix 0 e.inv) :
    let T := DeformationRetraction.coneSource b D ht hlow b' D' ht' hlow' hd e he r hψ
    IsHomogeneousMatrix 0 T.f ∧ IsHomogeneousMatrix 0 T.g := by
  refine ⟨IsHomogeneousMatrix.add (IsHomogeneousMatrix.sub ?_ ?_) ?_,
    IsHomogeneousMatrix.add ?_ ?_⟩
  · exact (hπ false).comp_eq (hf.comp_eq (c := 0) (hι' false))
  · exact (hπ false).comp_eq (hh.comp_eq (c := 0)
      ((hD.entry hπ hι false true).comp_eq (c := -1) (h₁.comp_eq (c := 0) (hι' true))))
  · exact (hπ true).comp_eq (h₁.comp_eq (c := 0) (hι' true))
  · exact (hπ' false).comp_eq (hg.comp_eq (c := 0) (hι false))
  · exact (hπ' true).comp_eq (h₂.comp_eq (c := 0) (hι true))

/-- Retracting the target of a cone in degree zero retracts the cone in degree zero. -/
theorem isHomogeneousMatrix_coneTarget {e : F false ≅ G false}
    {he : b.entry D false false ≫ e.hom = e.hom ≫ b'.entry D' false false}
    {r : DeformationRetraction (b.entry D true true) (b'.entry D' true true)}
    {hψ : e.inv ≫ b.entry D false true ≫ r.f = b'.entry D' false true}
    (hf : IsHomogeneousMatrix 0 r.f) (hg : IsHomogeneousMatrix 0 r.g)
    (hh : IsHomogeneousMatrix 1 r.h) (h₁ : IsHomogeneousMatrix 0 e.hom)
    (h₂ : IsHomogeneousMatrix 0 e.inv) :
    let T := DeformationRetraction.coneTarget b D ht hlow b' D' ht' hlow' hd e he r hψ
    IsHomogeneousMatrix 0 T.f ∧ IsHomogeneousMatrix 0 T.g := by
  refine ⟨IsHomogeneousMatrix.add ?_ ?_,
    IsHomogeneousMatrix.add (IsHomogeneousMatrix.sub ?_ ?_) ?_⟩
  · exact (hπ false).comp_eq (h₁.comp_eq (c := 0) (hι' false))
  · exact (hπ true).comp_eq (hf.comp_eq (c := 0) (hι' true))
  · exact (hπ' false).comp_eq (h₂.comp_eq (c := 0) (hι false))
  · exact (hπ' false).comp_eq (h₂.comp_eq (c := 0)
      ((hD.entry hπ hι false true).comp_eq (c := 0) (hh.comp_eq (c := 1) (hι true))))
  · exact (hπ' true).comp_eq (hg.comp_eq (c := 0) (hι true))

end Cone

end Canon.BarNatan

namespace Canon.UnorientedVirtualTangleDiagram

open BarNatan CategoryTheory UndottedCob

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {σ τ : Finset (Fin D.numCrossings)} {k : Type*} [CommRing k]

/-- The edges between blocks have degree minus one. -/
theorem isHomogeneousMatrix_blockEntry (hD : D.IsPlanar) (σ τ : Finset (Fin D.numCrossings)) :
    IsHomogeneousMatrix (-1) (blockEntry o k hD σ τ) := fun B B' => by
  refine Submodule.smul_mem _ _ ?_
  by_cases h : D.joinState o σ B ⋖ D.joinState o τ B'
  · rw [edgeEntry, dif_pos h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, degree_stateSaddle hD h, rfl⟩)
  · rw [edgeEntry_of_not_covBy h]
    exact Submodule.zero_mem _

/-- Capping in every state has degree one. -/
theorem LocalMatch.isHomogeneousMatrix_capBlock (M : LocalMatch D D o o σ τ Unit) (hD : D.IsPlanar)
    (m : ℕ) : IsHomogeneousMatrix 1 (M.capBlock k hD m) :=
  fun B B' => diagonal_mem_homDegree (d := 1)
    (φ := fun B : Finset O => ((-1) ^ (B.card + m) : k) • ((M.iso hD hD B).hom ≫ cap k _))
    (fun B => Submodule.smul_mem _ _ ((show ((0 : ℤ) + 1 = 1) from rfl) ▸ comp_mem_homDegree
      (relabelIso_mem_homDegree (R := k)
        (T := (stateSmoothing hD (D.joinState o τ B)).addCircles Unit)
        (M.circleEquiv hD hD B) (M.matching_eq hD hD B)).1
      (cap_mem_homDegree _))) B B'

/-- Giving birth in every state has degree one. -/
theorem LocalMatch.isHomogeneousMatrix_cupBlock (M : LocalMatch D D o o σ τ Unit) (hD : D.IsPlanar)
    (m : ℕ) : IsHomogeneousMatrix 1 (M.cupBlock k hD m) :=
  fun B B' => diagonal_mem_homDegree (d := 1)
    (φ := fun B : Finset O => ((-1) ^ (B.card + m) : k) • (cup k _ ≫ (M.iso hD hD B).inv))
    (fun B => Submodule.smul_mem _ _ ((show ((1 : ℤ) + 0 = 1) from rfl) ▸ comp_mem_homDegree
      (cup_mem_homDegree _)
      (relabelIso_mem_homDegree (R := k)
        (T := (stateSmoothing hD (D.joinState o τ B)).addCircles Unit)
        (M.circleEquiv hD hD B) (M.matching_eq hD hD B)).2)) B B'

variable {κ : Type} [DecidableEq κ] {loc : κ → Finset (Fin D.numCrossings)}

/-- Projecting to a block and including it have degree zero. -/
theorem isHomogeneousMatrix_stateSplitting (hD : D.IsPlanar)
    (h : Function.Bijective fun x : (_ : κ) × Finset O => D.joinState o (loc x.1) x.2) (a : κ) :
    IsHomogeneousMatrix 0 ((stateSplitting k hD h).π a) ∧
      IsHomogeneousMatrix 0 ((stateSplitting k hD h).ι a) := by
  unfold stateSplitting
  refine isHomogeneousMatrix_splitting (allStates k hD) (Equiv.ofBijective _ h)
    (fun a B => (⟨stateSmoothing hD (D.joinState o (loc a) B)⟩ : UndottedCob k b))
    (fun x => negOnePowIso _ (blockSign o (loc x.1) x.2)) (fun x => ⟨?_, ?_⟩) a
  · rw [negOnePowIso_hom]
    exact Submodule.smul_mem _ _ (id_mem_homDegree _)
  · rw [negOnePowIso_inv]
    exact Submodule.smul_mem _ _ (id_mem_homDegree _)

/-- Matched blocks with a sign have degree zero. -/
theorem LocalMatch.isHomogeneousMatrix_signedIso {D' : UnorientedVirtualTangleDiagram b}
    {o' : O ↪ Fin D'.numCrossings} {σ' : Finset (Fin D'.numCrossings)}
    (M : LocalMatch D D' o o' σ σ' Empty) (hD : D.IsPlanar) (hD' : D'.IsPlanar) (m : ℕ) :
    IsHomogeneousMatrix 0 (M.signedIso hD hD' k m).hom ∧
      IsHomogeneousMatrix 0 (M.signedIso hD hD' k m).inv := by
  have he : ∀ B, (M.iso₀ (k := k) hD hD' B).hom ∈ homDegree k 0 _ _ ∧
      (M.iso₀ (k := k) hD hD' B).inv ∈ homDegree k 0 _ _ := fun B => relabelIso_mem_homDegree _ _
  exact ⟨diagonal_mem_homDegree fun B => by simpa using Submodule.smul_mem _ _ (he B).1,
    diagonal_mem_homDegree fun B => by simpa using Submodule.smul_mem _ _ (he B).2⟩

/-- All edges have degree minus one. -/
theorem isHomogeneousMatrix_edgeMatrix (hD : D.IsPlanar) :
    IsHomogeneousMatrix (-1) (edgeMatrix k hD) := fun B B' => by
  show edgeEntry k hD B B' ∈ _
  by_cases h : B ⋖ B'
  · rw [edgeEntry, dif_pos h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, degree_stateSaddle hD h, rfl⟩)
  · rw [edgeEntry_of_not_covBy h]
    exact Submodule.zero_mem _

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.VirtualTangleDiagram

open BarNatan CategoryTheory UndottedCob UnorientedVirtualTangleDiagram

variable {b : ℕ} {D D' : VirtualTangleDiagram b} {k : Type*} [CommRing k]

/-- All states matched with a block have degree zero. -/
theorem isHomogeneousMatrix_matchedBlockIso {O : Type} [Fintype O] [LinearOrder O]
    {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
    {τ : Finset (Fin D.numCrossings)} {σ' : Finset (Fin D'.numCrossings)} (hD : D.IsPlanar)
    (hD' : D'.IsPlanar)
    (N : LocalMatch D.toUnorientedVirtualTangleDiagram D'.toUnorientedVirtualTangleDiagram o o'
      τ σ' Empty)
    (hwhole : Function.Bijective fun x : (_ : Unit) × Finset O => D'.joinState o' σ' x.2) :
    IsHomogeneousMatrix 0 (matchedBlockIso k hD hD' N hwhole).hom ∧
      IsHomogeneousMatrix 0 (matchedBlockIso k hD hD' N hwhole).inv := by
  have hs := isHomogeneousMatrix_stateSplitting (k := k) (loc := fun _ : Unit => σ') hD' hwhole ()
  have he : ∀ B, (N.iso₀ (k := k) hD hD' B).hom ∈ homDegree k 0 _ _ ∧
      (N.iso₀ (k := k) hD hD' B).inv ∈ homDegree k 0 _ _ := fun B =>
    relabelIso_mem_homDegree _ _
  exact ⟨IsHomogeneousMatrix.comp (d := 0) (e := 0)
      (diagonal_mem_homDegree fun B => (he B).1) hs.2,
    IsHomogeneousMatrix.comp (d := 0) (e := 0) hs.1 (diagonal_mem_homDegree fun B => (he B).2)⟩

/-- A retraction by matrices of degrees `a` and `-a` is a homotopy equivalence of that degree,
with these matrices as entries and split exactly. -/
theorem exists_homotopyEquiv_of_retraction (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (R : DeformationRetraction (edgeMatrix k hD) (edgeMatrix k hD'))
    (hf : Mat_.SupportedIn D.stateDegree D'.stateDegree 0 R.f)
    (hg : Mat_.SupportedIn D'.stateDegree D.stateDegree 0 R.g)
    (hh : Mat_.SupportedIn D.stateDegree D.stateDegree (-1) R.h) {a : ℤ}
    (hfa : IsHomogeneousMatrix a R.f) (hga : IsHomogeneousMatrix (-a) R.g) :
    ∃ e : HomotopyEquiv (D.bracket k hD) (D'.bracket k hD'),
      IsHomogeneousMap a e.hom ∧ IsHomogeneousMap (-a) e.inv ∧
      (∀ r (i : D.Layer r) (j : D'.Layer r), e.hom.f r i j = R.f i.1 j.1) ∧
      (∀ r (i : D'.Layer r) (j : D.Layer r), e.inv.f r i j = R.g i.1 j.1) ∧
      e.inv ≫ e.hom = 𝟙 _ := by
  obtain ⟨E, hE, hE'⟩ := Mat_.exists_homotopyEquiv_of_retraction D.stateDegree D'.stateDegree R
    (supportedIn_edgeMatrix hD _) (supportedIn_edgeMatrix hD' _) hf hg hh
    (block_edgeMatrix_comp hD) (block_edgeMatrix_comp hD')
  refine ⟨E, fun r i j => by rw [hE]; exact hfa i.1 j.1,
    fun r i j => by rw [hE']; exact hga i.1 j.1, fun r i j => congrFun (congrFun (hE r) i) j,
    fun r i j => congrFun (congrFun (hE' r) i) j, HomologicalComplex.hom_ext _ _ fun r => ?_⟩
  show E.inv.f r ≫ E.hom.f r = _
  rw [hE, hE']
  refine (Mat_.block_comp D'.stateDegree D.stateDegree
    D'.stateDegree R.g R.f hg (add_zero r)).symm.trans ?_
  rw [R.g_f, Mat_.block_id]
  rfl

/-- Retractions of degree zero of the states of two codes onto one matrix give an equivalence of
degree zero, by the products of their matrices. -/
theorem exists_homotopyEquiv_of_common_retraction (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {Z : Mat_ (UndottedCob k b)} {deg : Z.ι → ℤ} {dZ : Z ⟶ Z}
    (R : DeformationRetraction (edgeMatrix k hD) dZ)
    (R' : DeformationRetraction (edgeMatrix k hD') dZ)
    (hR : Mat_.IsHomogeneous D.stateDegree deg R) (hR' : Mat_.IsHomogeneous D'.stateDegree deg R')
    (h : IsHomogeneousMatrix 0 R.f ∧ IsHomogeneousMatrix 0 R.g)
    (h' : IsHomogeneousMatrix 0 R'.f ∧ IsHomogeneousMatrix 0 R'.g) :
    ∃ e : HomotopyEquiv (D.bracket k hD) (D'.bracket k hD'),
      IsHomogeneousMap 0 e.hom ∧ IsHomogeneousMap 0 e.inv ∧
      (∀ r (i : D.Layer r) (j : D'.Layer r), e.hom.f r i j = (R.f ≫ R'.g) i.1 j.1) ∧
      ∀ r (i : D'.Layer r) (j : D.Layer r), e.inv.f r i j = (R'.f ≫ R.g) i.1 j.1 := by
  have hZ : Mat_.SupportedIn deg deg 1 dZ := by
    rw [R.eq_comp]
    exact hR.2.comp ((supportedIn_edgeMatrix hD _).comp hR.1 (add_zero 1)) (zero_add 1)
  have sq : ∀ r, Mat_.block deg deg dZ r (r + 1) ≫ Mat_.block deg deg dZ (r + 1) (r + 1 + 1) = 0 :=
    fun r => by
      rw [← Mat_.block_comp deg deg deg dZ dZ hZ rfl,
        R.comp_self_eq_zero (edgeMatrix_comp_self hD)]
      rfl
  obtain ⟨E, hE, hE'⟩ := Mat_.exists_homotopyEquiv_of_retraction D.stateDegree deg R
    (supportedIn_edgeMatrix hD _) hZ hR.1 hR.2 hR.3 (block_edgeMatrix_comp hD) sq
  obtain ⟨E₁, hE₁, hE₁'⟩ := Mat_.exists_homotopyEquiv_of_retraction D'.stateDegree deg R'
    (supportedIn_edgeMatrix hD' _) hZ hR'.1 hR'.2 hR'.3 (block_edgeMatrix_comp hD') sq
  have a₁ : IsHomogeneousMap 0 E.hom := fun r i j => by rw [hE]; exact h.1 i.1 j.1
  have a₂ : IsHomogeneousMap 0 E.inv := fun r i j => by rw [hE']; exact h.2 i.1 j.1
  have b₁ : IsHomogeneousMap 0 E₁.hom := fun r i j => by rw [hE₁]; exact h'.1 i.1 j.1
  have b₂ : IsHomogeneousMap 0 E₁.inv := fun r i j => by rw [hE₁']; exact h'.2 i.1 j.1
  have c₁ := a₁.comp b₂
  have c₂ := b₁.comp a₂
  rw [add_zero] at c₁ c₂
  refine ⟨E.trans E₁.symm, c₁, c₂, fun r i j => ?_, fun r i j => ?_⟩
  · show (E.hom.f r ≫ E₁.inv.f r) i j = _
    rw [hE, hE₁', ← Mat_.block_comp D.stateDegree deg D'.stateDegree R.f R'.g hR.1 (add_zero r)]
    rfl
  · show (E₁.hom.f r ≫ E.inv.f r) i j = _
    rw [hE₁, hE', ← Mat_.block_comp D'.stateDegree deg D.stateDegree R'.f R.g hR'.1 (add_zero r)]
    rfl

end Canon.VirtualTangleDiagram

end
