/-
The relations of the G2 spider among single strands.
-/
import Canon.Skein.Spider.G2Web

/-!
# The relations that the G2 spider imposes on webs of single strands

Of the relations on webs of single and double strands only those among single strands are
combinations of webs of single strands.
-/

universe u

open CategoryTheory PresentedBicategory

namespace Skein.G2

open PlanarWebSignature

variable {K : Type u} [CommRing K] {v : Kˣ}

/-- The part of a layer on single strands, zero if a double strand is in it. -/
def singlePart (x : signature.Layer) : singleSignature.Diagram K :=
  if Strand.double ∈ x.1 ++ x.2.2 then 0 else
    match x.2.1 with
    | .cup Strand.single => layer K (x.1.map fun _ => ()) (.cup ()) (x.2.2.map fun _ => ())
    | .cap Strand.single => layer K (x.1.map fun _ => ()) (.cap ()) (x.2.2.map fun _ => ())
    | .vertex none => layer K (x.1.map fun _ => ()) (.vertex ()) (x.2.2.map fun _ => ())
    | _ => 0

/-- A combination of webs of single strands is the single part of its image. -/
theorem lift_singlePart_embedSingle (m : singleSignature.Diagram K) :
    FreeAlgebra.lift K (singlePart (K := K)) (embedSingle m) = m := by
  refine DFunLike.congr_fun (?_ : (FreeAlgebra.lift K (singlePart (K := K))).comp embedSingle =
    AlgHom.id K (singleSignature.Diagram K)) m
  refine FreeAlgebra.hom_ext (funext fun x => ?_)
  obtain ⟨l, p, r⟩ := x
  have e : ∀ w : List Unit, List.replicate w.length () = w := by
    intro w; induction w <;> simp_all [List.replicate_succ]
  rcases p with c | c | c <;> simp [embedSingle, layer, singlePart, singlePiece, e]

/-- Only the relations among single strands are imposed in the spider: what holds of zero and of
these six holds of everything imposed. -/
theorem singleRelations_induction
    {P : List singleSignature.Colour → List singleSignature.Colour →
      singleSignature.Diagram K → Prop}
    {s t : List singleSignature.Colour} {m : singleSignature.Diagram K}
    (h : m ∈ singleRelations v s t)
    (zero : ∀ s t, P s t 0)
    (loop : P [] []
      (layerProd K loopLayers -
      (power v 10 + power v 8 + power v 2 + 1 + power v (-2) + power v (-8) + power v (-10)) • 1))
    (monogon : P [] (strands 1)
      (layerProd K monogonLayers))
    (bigon : P (strands 1) (strands 1)
      (layerProd K bigonLayers +
        (power v 6 + power v 4 + power v 2 + power v (-2) + power v (-4) + power v (-6)) • 1))
    (triangle : P [] (strands 3)
      (layerProd K (polygonLayers 1) -
      (power v 4 + 1 + power v (-4)) • layerProd K [between 0 (.vertex ()) 0]))
    (square : P [] (strands 4)
      (layerProd K (polygonLayers 2) +
      (power v 2 + power v (-2)) •
        (layerProd K treeLayers + rotated 4 (layerProd K treeLayers)) -
      (power v 2 + 1 + power v (-2)) •
        (layerProd K [between 0 (.cup ()) 0, between 2 (.cup ()) 0] +
          layerProd K [between 0 (.cup ()) 0, between 1 (.cup ()) 1])))
    (pentagon : P [] (strands 5)
      (layerProd K (polygonLayers 3) -
      ∑ i ∈ Finset.range 5,
        (rotated 5)^[i] (layerProd K fiveTreeLayers - layerProd K strandVertexLayers))) :
    P s t m := by
  have inj : ∀ {l l' : List singleSignature.Colour}, singleWord l = singleWord l' → l = l' :=
    fun h => List.ext_getElem (by simpa using congrArg List.length h) fun _ _ _ => rfl
  -- a double strand cannot be in the image of `embedSingle`
  have dead : ∀ (d : List signature.Layer) (w : singleSignature.Diagram K),
      FreeAlgebra.lift K (singlePart (K := K)) (layerProd K d) = 0 →
        embedSingle m = layerProd K d - embedSingle w → m = 0 := by
    intro d w hd he
    have hm := congrArg (FreeAlgebra.lift K (singlePart (K := K))) he
    rw [map_sub, hd, lift_singlePart_embedSingle, lift_singlePart_embedSingle, zero_sub] at hm
    rw [hm, map_neg, eq_comm, sub_eq_neg_self] at he
    have := congrArg (FreeAlgebra.lift K fun _ : signature.Layer => (1 : K)) he
    have : Subsingleton K := subsingleton_of_zero_eq_one
      (by simpa [layerProd, map_list_prod, List.map_map, Function.comp_def] using this.symm)
    exact (one_smul K m).symm.trans (by rw [Subsingleton.elim (1 : K) 0, zero_smul])
  have fin : ∀ {s' t' : List singleSignature.Colour} {m' : singleSignature.Diagram K}, P s' t' m' →
      embedSingle m = embedSingle m' → singleWord s = singleWord s' →
        singleWord t = singleWord t' → P s t m := by
    intro s' t' m' hP hm hs ht
    obtain rfl := inj hs
    obtain rfl := inj ht
    have := congrArg (FreeAlgebra.lift K (singlePart (K := K))) hm
    rw [lift_singlePart_embedSingle, lift_singlePart_embedSingle] at this
    exact this ▸ hP
  suffices key : ∀ {S T : List signature.Colour} {M : signature.Diagram K},
      Relation v S T M → singleWord s = S → singleWord t = T → embedSingle m = M → P s t m from
    key h rfl rfl rfl
  intro S T M h hs ht hm
  cases h
  case loop => exact fin loop hm hs ht
  case monogon => exact fin monogon hm hs ht
  case bigon => exact fin bigon hm hs ht
  case triangle => exact fin triangle hm hs ht
  case square => exact fin square hm hs ht
  case pentagon => exact fin pentagon hm hs ht
  case doubleLoop =>
    suffices m = 0 from this ▸ zero s t
    refine dead doubleLoopLayers ((power v 18 + power v 12 + power v 10 + power v 8 +
      power v 6 + power v 2 + 2 + power v (-2) + power v (-6) + power v (-8) + power v (-10) +
      power v (-12) + power v (-18)) • 1) ?_ (hm.trans ?_)
    · simp [doubleLoopLayers, layerProd, singlePart]
    · rw [map_smul, map_one]
  case doubleEdge a b ha hb =>
    suffices m = 0 from this ▸ zero s t
    refine dead doubleEdgeLayers _ ?_ hm
    simp [doubleEdgeLayers, layerProd, singlePart]
  -- the relations with double ends
  all_goals
    have hd : Strand.double ∈ singleWord t := by simp only [ht, List.mem_cons, true_or]
    simp at hd

end Skein.G2
